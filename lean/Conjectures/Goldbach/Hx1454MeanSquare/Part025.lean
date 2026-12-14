import Conjectures.Goldbach.Hx1454MeanSquare.Part018
import Conjectures.Goldbach.Hx1454MeanSquare.Part021
import Conjectures.Goldbach.Hx1454MeanSquare.Part022
import Conjectures.Goldbach.Hx1454MeanSquare.Part024

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ScreenTags -/
section
namespace HXMS19.PrimeCut

open Boxes Finset

def endKey (x : ℕ) : ℕ := x.primeFactors.sup id

theorem endKey_le {x : ℕ} (hx : 0 < x) : endKey x ≤ x :=
  Finset.sup_le fun _ hp => Nat.le_of_dvd hx (Nat.mem_primeFactors.mp hp).2.1

private theorem endKey_prefix {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hpre : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) : endKey (d*p) = p := by
  apply le_antisymm
  · refine Finset.sup_le fun q hq => ?_
    obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    rcases hq.dvd_mul.mp hdiv with h | h
    · exact hpre q hq h
    · exact Nat.le_of_dvd hp.pos h
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr
      ⟨hp,dvd_mul_left p d,(Nat.mul_pos hd hp.pos).ne'⟩)

variable {K A : ℕ} {c : Bool × ℕ} {z u : Tag}

private theorem last_iff (hz : z ∈ slice K (atomBand A) c) : c.1 = true ↔ z.2.2 = 1 := by
  rw [← (mem_filter.mp hz).2]
  simp [sliceKey]

private theorem passes_screen (hk : 1 < K) (ha : K^2 < A) (hz : z ∈ slice K (atomBand A) c) :
    shortPart z * longPart z ∈ atomBand A ∧
      (c.1 = true ∨ endKey (shortPart z) ≤ (longPart z).minFac) := by
  obtain ⟨ho,hs,_⟩ := member_window hk ha hz
  rw [recover]
  refine ⟨ho,?_⟩
  rcases eq_or_lt_of_le (show 1 ≤ z.2.2 from hs.2.2.2.1) with h | h
  · exact Or.inl ((last_iff hz).mpr h.symm)
  obtain ⟨_,hd,hp,_,_,hpre,hmin⟩ := (stop_internal h).mp hs
  right
  simpa only [shortPart,longPart,ite_eq_right h.ne',endKey_prefix hd hp hpre] using hmin

private theorem join_parts (hk : 1 < K) (ha : K^2 < A)
    (hz : z ∈ slice K (atomBand A) c) (hu : u ∈ slice K (atomBand A) c)
    (hm : shortPart z * longPart u ∈ atomBand A)
    (hf : c.1 = true ∨ endKey (shortPart z) ≤ (longPart u).minFac) :
    ∃ v ∈ slice K (atomBand A) c, (shortPart v,longPart v) = (shortPart z,longPart u) := by
  have high (m : ℕ) (h : m ∈ atomBand A) : K^2 < m := ha.trans_le (mem_Ico.mp h).1
  have keep (v : Tag) (hs : Stop K (shortPart z * longPart u) v.1 v.2.1 v.2.2)
      (he : sliceKey v = sliceKey z) : v ∈ slice K (atomBand A) c := by
    refine mem_filter.mpr ⟨(mem_records hk high v).mpr ?_,he.trans (mem_filter.mp hz).2⟩
    rw [show original v = shortPart z * longPart u from hs.1]
    exact ⟨hm,hs⟩
  obtain ⟨hzo,hzs,_⟩ := member_window hk ha hz
  obtain ⟨huo,hus,_⟩ := member_window hk ha hu
  by_cases hc : c.1 = true
  · have hz1 := (last_iff hz).mp hc
    have hu1 := (last_iff hu).mp hc
    rw [hz1] at hzs
    rw [hu1] at hus
    obtain ⟨_,_,_,hp⟩ := (stop_last hk (high _ hzo)).mp hzs
    obtain ⟨_,hj,hjk,_⟩ := (stop_last hk (high _ huo)).mp hus
    refine ⟨(u.1,z.2.1,1),keep _ ?_ ?_,?_⟩
    · refine (stop_last hk (high _ hm)).mpr ⟨?_,hj,hjk,hp⟩
      simp [shortPart,longPart,hz1,hu1,mul_comm]
    · simp [sliceKey,shortPart,hz1]
    · simp [shortPart,longPart,hz1,hu1]
  · have hb : 1 < z.2.2 := lt_of_le_of_ne hzs.2.2.2.1 (Ne.symm (mt (last_iff hz).mpr hc))
    have ht : 1 < u.2.2 := lt_of_le_of_ne hus.2.2.2.1 (Ne.symm (mt (last_iff hu).mpr hc))
    obtain ⟨_,hd,hp,hdk,hkd,hpre,_⟩ := (stop_internal hb).mp hzs
    refine ⟨(z.1,z.2.1,u.2.2),keep _ ?_ ?_,?_⟩
    · refine (stop_internal ht).mpr ⟨?_,hd,hp,hdk,hkd,hpre,?_⟩
      · simp [shortPart,longPart,hb.ne',ht.ne']
      · simpa only [shortPart,longPart,ite_eq_right hb.ne',ite_eq_right ht.ne',
          endKey_prefix hd hp hpre] using hf.resolve_left hc
    · simp [sliceKey,shortPart,hb.ne',ht.ne']
    · simp [shortPart,longPart,hb.ne',ht.ne']

theorem slice_rect (hk : 1 < K) (ha : K^2 < A) (w : ℕ → ℕ → ℂ) :
    let R := slice K (atomBand A) c
    (∑ z ∈ R, w (shortPart z) (longPart z)) =
      ∑ y ∈ R.image longPart, ∑ x ∈ R.image shortPart,
        if x*y ∈ atomBand A ∧ (c.1 = true ∨ endKey x ≤ y.minFac) then w x y else 0 := by
  intro R
  have canonical (v : Tag) (hv : v ∈ R) : ofAtom K (shortPart v * longPart v) = v := by
    rw [recover]
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    rw [original_ofAtom hk (ha.trans_le (mem_Ico.mp hm).1)]
  calc
    _ = ∑ p ∈ R.image shortPart ×ˢ R.image longPart with
          p.1*p.2 ∈ atomBand A ∧ (c.1 = true ∨ endKey p.1 ≤ p.2.minFac), w p.1 p.2 := by
      refine sum_bij (fun z _ => (shortPart z,longPart z)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,
          passes_screen hk ha hz⟩
      · intro z hz u hu he
        exact (canonical z hz).symm.trans ((congrArg (fun p : ℕ × ℕ => ofAtom K (p.1*p.2)) he).trans
          (canonical u hu))
      · rintro ⟨x,y⟩ h
        obtain ⟨hxy,hm,hf⟩ := mem_filter.mp h
        obtain ⟨hx,hy⟩ := mem_product.mp hxy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        obtain ⟨v,hv,he⟩ := join_parts hk ha hz hu hm hf
        exact ⟨v,hv,he⟩
    _ = _ := by rw [sum_filter,sum_product_right]

end HXMS19.PrimeCut
end

/- Goldbach19.WindowKeys -/
section
namespace HXMS19.Collision

variable {α β : Type}

def windowKeys (Y A : ℕ) (x : α → ℕ) (y : β → ℕ) : List ((α → ℕ) × (β → ℕ)) :=
  [(x, fun m => (2*A-1)/y m + 1), (fun s => Y - x s, fun m => Y - (A-1)/y m)]

variable {Y A : ℕ} {x : α → ℕ} {y : β → ℕ} {s : α} {m : β}

private theorem windowKeys_iff (hA : 0 < A) (hx : x s ≤ Y) (hy : 0 < y m) :
    (windowKeys Y A x y).all (fun c => decide (c.1 s < c.2 m)) = true ↔
      x s * y m ∈ Finset.Ico A (2*A) := by
  have hflip : Y - x s < Y - (A-1)/y m ↔ (A-1)/y m < x s := by omega
  simp only [windowKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [Nat.lt_add_one_iff, Nat.le_div_iff_mul_le hy, hflip, Nat.div_lt_iff_lt_mul hy,
    Finset.mem_Ico]
  omega

theorem screened_window {f : β → α → ℂ} (hA : 0 < A) (hx : x s ≤ Y) (hy : 0 < y m) :
    screened f (windowKeys Y A x y) m s =
      if x s * y m ∈ Finset.Ico A (2*A) then f m s else 0 := by
  simp only [screened, windowKeys_iff hA hx hy, mul_ite, mul_one, mul_zero]

theorem screened_window_head {f : β → α → ℂ} {p : α → ℕ}
    (hA : 0 < A) (hx : x s ≤ Y) (hy : 0 < y m) :
    screened f ((p, fun m => (y m).minFac + 1) :: windowKeys Y A x y) m s =
      if x s * y m ∈ Finset.Ico A (2*A) ∧ p s ≤ (y m).minFac then f m s else 0 := by
  simp only [screened, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_add_one_iff,
    windowKeys_iff hA hx hy, and_comm, mul_ite, mul_one, mul_zero]

theorem windowKeys_le {c : (α → ℕ) × (β → ℕ)} (hx : x s ≤ Y) (hc : c ∈ windowKeys Y A x y) :
    c.1 s ≤ Y := by
  rw [windowKeys, List.mem_cons, List.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact hx
  · exact Nat.sub_le _ _

end HXMS19.Collision
end

/- Goldbach19.ScreenRectangle -/
section
namespace HXMS19.Boxes.SliceScreen

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

def keys (Y A : ℕ) (c : Bool × ℕ) : List ((ShortLabel → ℕ) × (LongLabel → ℕ)) :=
  ((fun u => if c.1 then 0 else endKey u.2.1), fun m => m.1.minFac + 1) ::
    windowKeys Y A (fun u => u.2.1) Prod.fst

theorem keys_le {Y A : ℕ} {u : ShortLabel} (hu : 0 < u.2.1) (hx : u.2.1 ≤ Y)
    {r : (ShortLabel → ℕ) × (LongLabel → ℕ)} (hr : r ∈ keys Y A c) : r.1 u ≤ Y := by
  rcases List.mem_cons.mp hr with rfl|hr
  · change (if c.1 then 0 else endKey u.2.1) ≤ Y
    split
    · exact Nat.zero_le _
    exact (endKey_le hu).trans hx
  exact windowKeys_le (s:=u) (x:=fun w : ShortLabel => w.2.1) hx hr

private theorem keys_apply {Y A : ℕ} {u : ShortLabel} {m : LongLabel}
    (g : LongLabel → ShortLabel → ℂ) (hA : 0 < A) (hx : u.2.1 ≤ Y) (hy : 0 < m.1) :
    screened g (keys Y A c) m u =
      if u.2.1*m.1 ∈ atomBand A ∧ (c.1 = true ∨ endKey u.2.1 ≤ m.1.minFac)
      then g m u else 0 := by
  unfold keys
  rw [screened_window_head (x:=fun w : ShortLabel => w.2.1) (s:=u)
    (y:=Prod.fst) (m:=m) hA hx hy]
  by_cases h : c.1 = true <;> simp [h,atomBand]

noncomputable def test (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i l : Part j) (K : ℕ) (c : Bool × ℕ) (a b : ℕ → ℂ) : ℂ :=
  screenedSum (shortLabels J (xs K (width s i) c) (width s l))
    (longLabels X (ys K (width s i) c) (longEnd X (length s) (2^c.2*width s l)))
    X t pairKey longKey (shortCoeff ψ X j t l a) (longCoeff s i l b) (keys (4*X) (width s i) c)
    shortKey (fun m => smooth ψ X (longKey m))

private noncomputable def raw (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i l : Part j) (K : ℕ) (c : Bool × ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ y ∈ ys K (width s i) c, ∑ x ∈ xs K (width s i) c,
    ∑ n ∈ Icc 1 (4*X), ∑ z ∈ atomBand (width s l),
      if x*y ∈ atomBand (width s i) ∧ (c.1 = true ∨ endKey x ≤ y.minFac) then
        term ψ X t J s i l x y n z (a x * b y) else 0

set_option maxRecDepth 4096 in
private theorem raw_eq_test (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (a b : ℕ → ℂ) :
    raw ψ X t J s i l (2^k) c a b = test ψ X t J s i l (2^k) c a b := by
  unfold raw test screenedSum longLabels
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  by_cases h : y*n ≤ longEnd X (length s) (2^c.2*width s l)
  · rw [ite_eq_left h,shortLabels,sum_product_right,mul_sum,sum_product]
    refine sum_congr rfl fun x hu => ?_
    refine sum_congr rfl fun z hz => ?_
    have hp : 0 < x*z*(y*n) := Nat.mul_pos
      (Nat.mul_pos (xs_bounds hb hu).1 ((width_pos s l).trans_le (mem_Ico.mp hz).1))
      (Nat.mul_pos (ys_bounds hb hy).1 (mem_Icc.mp hn).1)
    rw [term_phase a b hp,mul_sum]
    by_cases hxy : x*y ∈ atomBand (width s i) ∧ (c.1 = true ∨ endKey x ≤ y.minFac)
    · rw [ite_eq_left hxy]
      refine sum_congr rfl fun r _ => ?_
      rw [keys_apply (u:=(r,x,z)) (m:=(y,n)) _ (width_pos s i)
        (xs_bounds hb hu).2.1 (ys_bounds hb hy).1,ite_eq_left hxy]
    rw [ite_eq_right hxy]
    symm
    refine sum_eq_zero fun r _ => ?_
    rw [keys_apply (u:=(r,x,z)) (m:=(y,n)) _ (width_pos s i)
      (xs_bounds hb hu).2.1 (ys_bounds hb hy).1,ite_eq_right hxy,mul_zero,mul_zero]
  rw [ite_eq_right h]
  refine sum_eq_zero fun x hu => sum_eq_zero fun z hz => ?_
  rw [term_zero hψ hx hb hu hy hz h,ite_self]

set_option maxRecDepth 4096 in

theorem slice_pairing_eq (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (a b : Bool → ℕ → ℂ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y):ℂ) =
      a false x * b false y + a true x * b true y) :
    slicePairing ψ X t J s i (2^k) c =
      test ψ X t J s i l (2^k) c (a false) (b false) +
      test ψ X t J s i l (2^k) c (a true) (b true) := by
  apply (slice_rect (c:=c) hb.start hb.below
    (fun x y => atomContribution s i (testWeight ψ X t J) (x*y))).trans
  rw [← raw_eq_test hψ hx hb,← raw_eq_test hψ hx hb]
  unfold raw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hu => ?_
  have hu' := (xs_bounds hb hu).1
  have hy' := (ys_bounds hb hy).1
  rw [atom_rectangle hψ hx hb.distinct (Nat.mul_pos hu' hy'),h x y hu' hy',← sum_add_distrib]
  by_cases hxy : x*y ∈ atomBand (width s i) ∧ (c.1 = true ∨ endKey x ≤ y.minFac)
  · simp only [ite_eq_left hxy,term,mul_add,add_mul,sum_add_distrib]
  simp only [ite_eq_right hxy,sum_const_zero,add_zero]

end HXMS19.Boxes.SliceScreen
end

/- Goldbach19.ScreenFibres -/
section
namespace HXMS19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

theorem screen_long_fibre (E : Finset (ℕ × ℕ)) (n : ℕ) (hn : 0 < n) :
    (E.filter fun m => m.1 * m.2 = n).card ≤ n.divisors.card := by
  calc
    _ ≤ n.divisorsAntidiagonal.card := by
      apply card_le_card
      intro m hm
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hm).2, hn.ne'⟩
    _ = _ := by rw [← Nat.map_div_right_divisors, card_map]

theorem screen_short_fibre (S : Finset (ℕ × ℕ × ℕ)) (w : ℕ × ℕ) (hw : 0 < w.2) :
    (S.filter fun s => (s.1, s.2.1 * s.2.2) = w).card ≤ w.2.divisors.card := by
  refine le_trans ?_ (screen_long_fibre (S.image Prod.snd) w.2 hw)
  apply card_le_card_of_injOn Prod.snd
  · intro s hs
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_image_of_mem _ hs, congrArg Prod.snd he⟩
  · intro s hs t ht hst
    have he := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    exact Prod.ext (Prod.ext_iff.mp he).1 hst

variable {Y j : ℕ}

private theorem screen_factor (s : Shape Y j) (A : Finset (Part j)) (i : Part j) (k : ℕ)
    {M : ℝ} (hM : 1 ≤ M) (hl : i = .inr (.inr ()) → |Real.log k| ≤ M) :
    |(if i ∈ A then band (atom Y j i) (level s i) else 1) k| ≤ M := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    change |if Nat.log 2 k = level s i then atom Y j i k else 0| ≤ M
    split
    · rcases i with u | u
      · apply le_trans _ hM
        change |paperMoebius ⌊Real.sqrt Y⌋₊ k| ≤ 1
        rw [paperMoebius_apply (Nat.cast_nonneg _)]
        split
        · exact_mod_cast (abs_moebius_le_one (n := k))
        simp
      rcases u with u | ⟨⟩
      · apply le_trans _ hM
        change |(zeta : ArithmeticFunction ℝ) k| ≤ 1
        rw [natCoe_apply, zeta_apply]
        split <;> simp
      change |log k| ≤ M
      rw [log_apply]
      exact hl rfl
    simpa only [abs_zero] using h0
  rw [ite_eq_right hi, ArithmeticFunction.one_apply]
  split <;> simp [hM, h0]

private theorem screen_tuple_dvd {ι : Type*} [Fintype ι] {n : ℕ} {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

private theorem screen_tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset, prod_const, card_univ]

private theorem screen_tuple (s : Shape Y j) (A : Finset (Part j)) {n : ℕ} {m : Part j → ℕ}
    (hm : m ∈ factorTuples (Part j) n) :
    |∏ i, (if i ∈ A then band (atom Y j i) (level s i) else 1) (m i)| ≤
      1 + Real.log n := by
  let l : Part j := .inr (.inr ())
  have hd := screen_tuple_dvd hm l
  have h1 : 1 ≤ (m l : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hle : (m l : ℝ) ≤ n := Nat.cast_le.mpr (Nat.divisor_le hd)
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ l)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun i hi => screen_factor s A i (m i) le_rfl (fun he => ((mem_erase.mp hi).1 he).elim)))).trans
  refine screen_factor s A l (m l) (le_add_of_nonneg_right (Real.log_nonneg (h1.trans hle)))
    (fun _ => ?_)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (zero_lt_one.trans_le h1) hle).trans (le_add_of_nonneg_left zero_le_one)

theorem screen_side_bound (s : Shape Y j) (A : Finset (Part j)) (hj : j ∈ Icc 1 40)
    {n : ℕ} (hn : 0 < n) :
    |side s A n| ≤ (n.divisors.card : ℝ)^80 * (1 + Real.log n) := by
  have h1 : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n, Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using screen_tuple_card (Part j) n
  rw [side, prod_apply_eq_sum_factorTuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => screen_tuple s A hm).trans
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

end HXMS19.Boxes
end

/- Goldbach19.ScreenShort -/
section
namespace HXMS19.Boxes.SliceScreen

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem short_estimates (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (a : ℕ → ℂ) (ha : ∀ x z : ℕ, 1 ≤ x → x ≤ 4*X → 1 ≤ z → z ≤ 4*X →
      ‖a x * (atom (4*X) j l z : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ))) :
    let W := 2^c.2*width s l
    let U := Icc 1 (4*W)
    let S := shortLabels J (xs (2^k) (width s i) c) (width s l)
    (∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2^80*(W:ℝ)) ∧
    (∀ u ∈ S, pairKey u ∈ J ×ˢ U) ∧
    (∀ w ∈ J ×ˢ U, ((S.filter fun u => pairKey u = w).card:ℝ) ≤ D) ∧
    (∀ u ∈ S, ‖shortCoeff ψ X j t l a u‖ ≤ T) ∧
    (∀ u ∈ S, shortKey u < 2^depth (4*X)) := by
  intro W U S
  have hw : 0 < W := Nat.mul_pos (by positivity) (width_pos s l)
  have hsub : U ⊆ Icc 1 (4*X) :=
    Icc_subset_Icc le_rfl ((short_width hb).trans hb.five.narrow.flat.product.upper.le)
  have hp (u : ShortLabel) (hu : u ∈ S) : pairKey u ∈ J ×ˢ U := by
    obtain ⟨hr,hxz⟩ := mem_product.mp hu
    obtain ⟨hx,hz⟩ := mem_product.mp hxz
    have h := short_bounds hb hx hz
    exact mem_product.mpr ⟨hr,mem_Icc.mpr ⟨hw.trans_le h.1,h.2.1⟩⟩
  refine ⟨?_,hp,?_,?_,?_⟩
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    refine ⟨h1,?_⟩
    exact_mod_cast h2.trans (Nat.mul_le_mul_right W (by decide : 4 ≤ (2:ℕ)^80))
  · intro w hw'
    have hn := hsub (mem_product.mp hw').2
    exact (Nat.cast_le.mpr (screen_short_fibre S w (mem_Icc.mp hn).1)).trans (hD _ hn)
  · intro u hu
    obtain ⟨hx,hz⟩ := mem_product.mp (mem_product.mp hu).2
    obtain ⟨hx1,hx2,_⟩ := xs_bounds hb hx
    have hz1 := (width_pos s l).trans_le (mem_Ico.mp hz).1
    have hz2 := (Nat.le_mul_of_pos_left _ hx1).trans (short_bounds hb hx hz).2.2
    rw [shortCoeff,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phaseAt_bound _)).trans
      ((ha _ _ hx1 hx2 hz1 hz2).trans hT)
  · intro u hu
    have hn := hsub (mem_product.mp (hp u hu)).2
    exact lt_of_le_of_lt (mem_Icc.mp hn).2 (Nat.lt_pow_succ_log_self (by decide) _)

end HXMS19.Boxes.SliceScreen
end
