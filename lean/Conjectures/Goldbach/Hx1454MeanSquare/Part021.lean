import Conjectures.Goldbach.Hx1454MeanSquare.Part010
import Conjectures.Goldbach.Hx1454MeanSquare.Part012
import Conjectures.Goldbach.Hx1454MeanSquare.Part013
import Conjectures.Goldbach.Hx1454MeanSquare.Part019
import Conjectures.Goldbach.Hx1454MeanSquare.Part020

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.PrimeClasses -/
section
namespace HXMS19.PrimeCut

open Finset

theorem stop_internal {K m d p b : ℕ} (hb : 1 < b) :
    Stop K m d p b ↔ d*p*b=m ∧ 0 < d ∧ p.Prime ∧ d < K ∧ K ≤ d*p ∧
      (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧ p ≤ b.minFac := by
  constructor
  · rintro ⟨he, hd, hp, _, hlo, hhi, hpre, hpost⟩
    exact ⟨he, hd, hp, by exact_mod_cast hlo, by exact_mod_cast hhi, hpre,
      hpost b.minFac (Nat.minFac_prime hb.ne') (Nat.minFac_dvd b)⟩
  · rintro ⟨he, hd, hp, hlo, hhi, hpre, hmin⟩
    exact ⟨he, hd, hp, Nat.zero_lt_of_lt hb, by exact_mod_cast hlo, by exact_mod_cast hhi,
      hpre, fun q hq hqb => hmin.trans (Nat.minFac_le_of_dvd hq.two_le hqb)⟩

theorem internal_small {K m d p b : ℕ} (hb : 1 < b) (h : Stop K m d p b) :
    (d*p)^2 < K*m := by
  obtain ⟨he, hd, hp, hlo, _, _, hmin⟩ := (stop_internal hb).mp h
  have hb0 := Nat.zero_lt_of_lt hb
  have hlt : d*p < K*b :=
    (Nat.mul_le_mul_left d (hmin.trans (Nat.minFac_le hb0))).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlo hb0)
  calc
    (d*p)^2 = d*p * (d*p) := pow_two _
    _ < d*p * (K*b) := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hd hp.pos)
    _ = K*m := by rw [← he, mul_left_comm]

theorem last_prime_large {K m j p : ℕ} (hm : K^2 < m) (he : j*p=m) (hj : j < K) :
    K < p := by
  by_contra! h
  rw [← he, pow_two] at hm
  exact hm.not_ge (Nat.mul_le_mul hj.le h)

theorem stop_last {K m j p : ℕ} (hk : 1 < K) (hm : K^2 < m) :
    Stop K m j p 1 ↔ j*p=m ∧ 0 < j ∧ j < K ∧ p.Prime := by
  constructor
  · rintro ⟨he, hj, hp, _, hlo, _⟩
    exact ⟨by simpa using he, hj, by exact_mod_cast hlo, hp⟩
  · rintro ⟨he, hj, hlo, hp⟩
    have hkp := last_prime_large hm he hlo
    have hhi : K ≤ j*p := by rw [he]; nlinarith
    refine ⟨by simpa using he, hj, hp, Nat.one_pos, by exact_mod_cast hlo,
      by exact_mod_cast hhi, ?_, ?_⟩
    · exact fun q _ hqj => (Nat.le_of_dvd hj hqj).trans (hlo.trans hkp).le
    · exact fun q hq hq1 => (hq.ne_one (Nat.eq_one_of_dvd_one hq1)).elim

theorem stop_last_large {K m j p : ℕ} (hk : 1 < K) (hm : K^2 < m)
    (h : Stop K m j p 1) : K < p := by
  obtain ⟨he, _, hj, _⟩ := (stop_last hk hm).mp h
  exact last_prime_large hm he hj

private theorem prime_le_end {d p q : ℕ} (hp : p.Prime)
    (hpre : ∀ a : ℕ, a.Prime → a ∣ d → a ≤ p) (hq : q.Prime) (h : q ∣ d*p) :
    q ≤ p := by
  rcases hq.dvd_mul.mp h with h | h
  · exact hpre q hq h
  · exact Nat.le_of_dvd hp.pos h

theorem prefix_unique {d p e q : ℕ} (_hd : 0 < d) (hp : p.Prime)
    (hpre : ∀ a : ℕ, a.Prime → a ∣ d → a ≤ p) (_he : 0 < e) (hq : q.Prime)
    (hpre' : ∀ a : ℕ, a.Prime → a ∣ e → a ≤ q) (heq : d*p = e*q) :
    d = e ∧ p = q := by
  have hpq := prime_le_end hq hpre' hp (heq ▸ dvd_mul_left p d)
  have hqp := prime_le_end hp hpre hq (heq.symm ▸ dvd_mul_left q e)
  have h := le_antisymm hpq hqp
  subst q
  exact ⟨mul_right_cancel₀ hp.ne_zero heq, rfl⟩

def ClassI (K m : ℕ) : ℕ × ℕ × ℕ → Prop
  | (d,p,b) => 1 < b ∧ d*p*b=m ∧ 0 < d ∧ p.Prime ∧ d < K ∧ K ≤ d*p ∧
      (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧ p ≤ b.minFac

def ClassII (K m : ℕ) : ℕ × ℕ × ℕ → Prop
  | (j,p,b) => b = 1 ∧ j*p=m ∧ 0 < j ∧ j < K ∧ p.Prime

theorem classes_disjoint {K m : ℕ} {z : ℕ × ℕ × ℕ} (h : ClassI K m z) :
    ¬ ClassII K m z := by
  rcases z with ⟨d,p,b⟩
  simp only [ClassI, ClassII] at *
  exact fun h' => h.1.ne' h'.1

theorem stop_iff_classes {K m : ℕ} (hk : 1 < K) (hm : K^2 < m) (z : ℕ × ℕ × ℕ) :
    Stop K m z.1 z.2.1 z.2.2 ↔ ClassI K m z ∨ ClassII K m z := by
  rcases z with ⟨d,p,b⟩
  simp only [ClassI, ClassII]
  constructor
  · intro h
    rcases eq_or_lt_of_le (show 1 ≤ b from h.2.2.2.1) with h1 | hb
    · subst b
      exact Or.inr ⟨rfl, (stop_last hk hm).mp h⟩
    · exact Or.inl ⟨hb, (stop_internal hb).mp h⟩
  · rintro (⟨hb, h⟩ | ⟨rfl, h⟩)
    · exact (stop_internal hb).mpr h
    · exact (stop_last hk hm).mpr h

theorem exists_unique_class {K m : ℕ} (hk : 1 < K) (hm : K^2 < m) :
    ∃! z : ℕ × ℕ × ℕ, ClassI K m z ∨ ClassII K m z := by
  have hkm : K ≤ m := by nlinarith
  obtain ⟨z, hz, hu⟩ := exists_unique_stop (T := K) (m := m)
    (by exact_mod_cast hk) (by exact_mod_cast hkm)
  exact ⟨z, (stop_iff_classes hk hm z).mp hz, fun w hw =>
    hu w ((stop_iff_classes hk hm w).mpr hw)⟩

end HXMS19.PrimeCut
end

/- Goldbach19.PrimeSlice -/
section
namespace HXMS19.PrimeCut

open Finset Boxes

abbrev Tag := ℕ × ℕ × ℕ

def original (z : Tag) := z.1*z.2.1*z.2.2

def shortPart (z : Tag) := if z.2.2 = 1 then z.2.1 else z.1*z.2.1

def longPart (z : Tag) := if z.2.2 = 1 then z.1 else z.2.2

def sliceKey (z : Tag) : Bool × ℕ := (decide (z.2.2 = 1), Nat.log 2 (shortPart z))

theorem recover (z : Tag) : shortPart z * longPart z = original z := by
  unfold shortPart longPart original
  split
  next h => rw [h,mul_one,mul_comm]
  · rfl

noncomputable def ofAtom (K m : ℕ) : Tag :=
  if h : 1 < K ∧ K^2 < m then (exists_unique_class h.1 h.2).exists.choose
  else (1,1,1)

variable {K m Y : ℕ} {U : Finset ℕ}

theorem ofAtom_spec (hk : 1 < K) (hm : K^2 < m) :
    Stop K m (ofAtom K m).1 (ofAtom K m).2.1 (ofAtom K m).2.2 := by
  apply (stop_iff_classes hk hm _).mpr
  rw [ofAtom,dite_eq_left (And.intro hk hm)]
  exact (exists_unique_class hk hm).exists.choose_spec

theorem original_ofAtom (hk : 1 < K) (hm : K^2 < m) : original (ofAtom K m) = m :=
  (ofAtom_spec hk hm).1

noncomputable def records (K : ℕ) (U : Finset ℕ) : Finset Tag := U.image (ofAtom K)

theorem mem_records (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m) (z : Tag) :
    z ∈ records K U ↔ original z ∈ U ∧ Stop K (original z) z.1 z.2.1 z.2.2 := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    rw [original_ofAtom hk (hu _ hm)]
    exact ⟨hm,ofAtom_spec hk (hu _ hm)⟩
  · rintro ⟨hm,hs⟩
    have h := hu _ hm
    exact mem_image.mpr ⟨_,hm,(exists_unique_class hk h).unique
      ((stop_iff_classes hk h _).mp (ofAtom_spec hk h)) ((stop_iff_classes hk h _).mp hs)⟩

theorem short_range {z : Tag} (hk : 1 < K) (hm : K^2 < m)
    (h : Stop K m z.1 z.2.1 z.2.2) :
    K ≤ shortPart z ∧ shortPart z ≤ m := by
  have hprod : shortPart z * longPart z = m := (recover z).trans h.1
  have hl : 0 < longPart z := by
    unfold longPart
    split
    · exact h.2.1
    · exact h.2.2.2.1
  refine ⟨?_,(Nat.le_mul_of_pos_right _ hl).trans_eq hprod⟩
  unfold shortPart
  split
  next he =>
    rw [he] at h
    exact (stop_last_large hk hm h).le
  · exact_mod_cast h.2.2.2.2.2.1

theorem record_sum (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m) (w : ℕ → ℂ) :
    (∑ m ∈ U, w m) = ∑ z ∈ records K U, w (original z) := by
  have hinj : Set.InjOn (ofAtom K) (U : Set ℕ) := by
    intro a ha b hb he
    exact (original_ofAtom hk (hu a ha)).symm.trans
      ((congrArg original he).trans (original_ofAtom hk (hu b hb)))
  rw [records,sum_image hinj]
  exact sum_congr rfl fun m hm => congrArg w (original_ofAtom hk (hu _ hm)).symm

noncomputable def slice (K : ℕ) (U : Finset ℕ) (c : Bool × ℕ) : Finset Tag :=
  (records K U).filter fun z => sliceKey z = c

theorem slice_sum (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m ∧ m ≤ Y) (w : ℕ → ℂ) :
    (∑ m ∈ U, w m) =
      ∑ c ∈ (univ : Finset Bool) ×ˢ range (depth Y), ∑ z ∈ slice K U c, w (original z) := by
  have h := fun m hm => (hu m hm).1
  unfold slice
  rw [record_sum hk h, sum_fiberwise_eq_sum_filter]
  have hkey (z : Tag) (hz : z ∈ records K U) :
      sliceKey z ∈ (univ : Finset Bool) ×ˢ range (depth Y) := by
    obtain ⟨hu',hs⟩ := (mem_records hk h z).mp hz
    have ht := (short_range (z:=z) hk (h _ hu') hs).2.trans (hu _ hu').2
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ht))⟩
  rw [filter_eq_self.mpr hkey]

theorem select_slice (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m ∧ m ≤ Y)
    (w : ℕ → ℂ) (hn : 0 < ‖∑ m ∈ U, w m‖) :
    ∃ c : Bool × ℕ, c.2 < depth Y ∧ (slice K U c).Nonempty ∧
      ‖∑ m ∈ U, w m‖ ≤ 2*(depth Y:ℝ)*‖∑ z ∈ slice K U c, w (original z)‖ := by
  let C := (univ : Finset Bool) ×ˢ range (depth Y)
  let a (c : Bool × ℕ) := ∑ z ∈ slice K U c, w (original z)
  have h0 : C.Nonempty :=
    ⟨(false,0),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.succ_pos _)⟩⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image C (fun t => ‖a t‖) h0
  have hle : ‖∑ m ∈ U, w m‖ ≤ 2*(depth Y:ℝ)*‖a c‖ := by
    rw [slice_sum hk hu w]
    apply (norm_sum_le C a).trans
    apply (sum_le_sum hm).trans
    simp only [sum_const,nsmul_eq_mul,C,card_product,card_univ,Fintype.card_bool,card_range,
      Nat.cast_mul,Nat.cast_ofNat,le_refl]
  refine ⟨c,mem_range.mp (mem_product.mp hc).2,?_,hle⟩
  by_contra h
  have he := not_nonempty_iff_eq_empty.mp h
  have hh := hn.trans_le hle
  simp [a,he] at hh

end HXMS19.PrimeCut
end

/- Goldbach19.PrimeProduct -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j K : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

def atomBand (A : ℕ) := Ico A (2*A)

noncomputable def atomContribution (s : Shape (4*X) j) (i : Part j) (w : ℕ → ℂ) (k : ℕ) :
    ℂ := ∑ m ∈ Icc 1 (4*X), (rest s i m:ℂ) * ((atom (4*X) j i k:ℂ) * w (k*m))

theorem atom_sum (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (s : Shape (4*X) j) (i : Part j) :
    evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) =
      ∑ k ∈ atomBand (width s i), atomContribution s i (testWeight ψ X t J) k := by
  have hz (n : ℕ) (h : 4*X ≤ n) : testWeight ψ X t J n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    simp [testWeight, weights, hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
  rw [evaluate,split_piece s i]
  apply (rectangle _ _ (width_pos s i) _ (rest s i) _ hz (fun k h =>
    ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
  unfold atomContribution atomBand
  rw [sum_comm (s:=Ico (width s i) (2*width s i))]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k hk => by rw [band_value _ hk]

noncomputable def slicePairing (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i : Part j) (K : ℕ) (c : Bool × ℕ) : ℂ :=
  ∑ z ∈ slice K (atomBand (width s i)) c,
    atomContribution s i (testWeight ψ X t J) (shortPart z * longPart z)

set_option maxRecDepth 4096 in
theorem product_slice (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : ProductBlock ψ X δ t J V P j s) (i : Part j)
    (hk : 1 < K) (ha : K^2 < width s i) (hy : 2*width s i ≤ 4*X) :
    ∃ c : Bool × ℕ, c.2 < depth (4*X) ∧ (slice K (atomBand (width s i)) c).Nonempty ∧
      (J.card:ℝ)*V ≤ 2*(depth (4*X):ℝ)*loss (4*X)*‖slicePairing ψ X t J s i K c‖ := by
  have hu : ∀ m ∈ atomBand (width s i), K^2 < m ∧ m ≤ 4*X := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_Ico.mp hm
    exact ⟨ha.trans_le h1,h2.le.trans hy⟩
  have hp := hb.large
  rw [Large,atom_sum hψ hx t J s i] at hp
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.critical.2.1
  have hv := hb.block.2.1
  have h := (mul_pos hn hv).trans_le hp
  have hl := loss_pos (4*X)
  have hpos : 0 < ‖∑ m ∈ atomBand (width s i),
      atomContribution s i (testWeight ψ X t J) m‖ :=
    pos_of_mul_pos_right h hl.le
  obtain ⟨c,hc,he,hm⟩ := select_slice hk hu _ hpos
  refine ⟨c,hc,he,?_⟩
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left hm hl.le).trans_eq
  simp only [slicePairing,recover]
  ring

end HXMS19.Boxes
end

/- Goldbach19.SliceWidths -/
section
namespace HXMS19.PrimeCut

open Boxes Finset

variable {X K A D k a : ℕ} {z : Tag} {c : Bool × ℕ}

theorem member_window (hk : 1 < K) (ha : K^2 < A) (hz : z ∈ slice K (atomBand A) c) :
    original z ∈ atomBand A ∧ Stop K (original z) z.1 z.2.1 z.2.2 ∧
    K ≤ shortPart z ∧ shortPart z < 2*A ∧
    2^c.2 ≤ shortPart z ∧ shortPart z < 2*2^c.2 := by
  have hu (m : ℕ) (hm : m ∈ atomBand A) : K^2 < m := ha.trans_le (mem_Ico.mp hm).1
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  obtain ⟨ho,hs⟩ := (mem_records hk hu z).mp hm
  obtain ⟨hl,hr⟩ := short_range (z:=z) hk (hu _ ho) hs
  refine ⟨ho,hs,hl,hr.trans_lt (mem_Ico.mp ho).2,?_⟩
  rw [← he]
  have h0 := (Nat.zero_lt_of_lt (hk.trans_le hl)).ne'
  exact ⟨Nat.pow_log_le_self 2 h0, by
    change shortPart z < 2*2^(Nat.log 2 (shortPart z))
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _⟩

theorem slice_width (hk : 1 < (2:ℕ)^k) (ha : ((2:ℕ)^k)^2 < 2^a)
    (hs : (slice (2^k) (atomBand (2^a)) c).Nonempty) :
    (2:ℕ)^k ≤ 2^c.2 ∧ (2:ℕ)^c.2 ≤ 2^a ∧ (2:ℕ)^c.2 ∣ 2^a := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨_,_,hl,hr,_,_⟩ := member_window hk ha hz
  have he : Nat.log 2 (shortPart z) = c.2 := congrArg Prod.snd (mem_filter.mp hz).2
  have hl' := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have hr' : Nat.log 2 (shortPart z) < a+1 :=
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) (by rw [pow_succ,mul_comm]; exact hr)
  rw [he] at hl' hr'
  exact ⟨Nat.pow_le_pow_right (by decide) hl',Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt_succ hr'),pow_dvd_pow _ (Nat.le_of_lt_succ hr')⟩

theorem internal_width (hk : 1 < K) (ha : K^2 < A)
    (hz : z ∈ slice K (atomBand A) c) (hb : 1 < z.2.2) :
    ((2:ℕ)^c.2)^2 < 2*A*K := by
  obtain ⟨ho,hs,_,_,hl,_⟩ := member_window hk ha hz
  rw [shortPart,ite_eq_right hb.ne'] at hl
  apply (Nat.pow_le_pow_left hl 2).trans_lt
  apply (internal_small hb hs).trans
  rw [mul_comm K]
  exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp ho).2 (Nat.zero_lt_of_lt hk)

theorem large_slice_prime (hx : 0 < X) (hk : 1 < K) (ha : K^2 < A)
    (hz : z ∈ slice K (atomBand A) c)
    (hscale : 2*(A:ℝ)*K*(D:ℝ)^2 < (4*(X:ℝ))^(3/4:ℝ))
    (hlarge : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2*D) :
    z.2.2 = 1 ∧ shortPart z = z.2.1 ∧ z.2.1.Prime ∧
      longPart z = z.1 ∧ 0 < z.1 ∧ z.1 < K ∧ K < z.2.1 := by
  obtain ⟨ho,hs,_,_,_,_⟩ := member_window hk ha hz
  have hm := ha.trans_le (mem_Ico.mp ho).1
  have hb : z.2.2 = 1 := by
    by_contra h
    have hb' : 1 < z.2.2 := lt_of_le_of_ne hs.2.2.2.1 (Ne.symm h)
    have hq : ((2:ℝ)^c.2)^2 ≤ 2*A*K := by exact_mod_cast (internal_width hk ha hz hb').le
    have ht : (threshold X ^ 3)^2 = (4*(X:ℝ))^(3/4:ℝ) := by
      unfold threshold
      rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*(X:ℝ))]
      norm_num
    have hh := (threshold_bounds hx).2.2.2.trans_lt hlarge
    have hq' := pow_le_pow_left₀ (by unfold threshold; positivity) hh.le 2
    rw [ht, mul_pow] at hq'
    exact hscale.not_ge (hq'.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _)))
  have hs' : Stop K (original z) z.1 z.2.1 1 := by
    exact hb ▸ hs
  obtain ⟨he,hj,hk',hp⟩ := (stop_last hk hm).mp hs'
  exact ⟨hb,by simp [shortPart,hb],hp,by simp [longPart,hb],hj,hk',
    last_prime_large hm he hk'⟩

end HXMS19.PrimeCut
end

/- Goldbach19.FivePrefix -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem shortest_pair (hb : FiveBlock ψ X δ t J V P j s) :
    ∃ i ∈ bigAtoms s, ∃ l ∈ bigAtoms s, i ≠ l ∧ width s i ≤ width s l ∧
      width s i * (width s l)^4 ≤ length s := by
  have hne : (bigAtoms s).Nonempty := card_pos.mp (by rw [hb.number]; decide)
  obtain ⟨i,hi,hmin⟩ := exists_min_image (bigAtoms s) (width s) hne
  have hc : ((bigAtoms s).erase i).card = 4 := by
    rw [card_erase_of_mem hi,hb.number]
  have he : ((bigAtoms s).erase i).Nonempty := card_pos.mp (by rw [hc]; decide)
  obtain ⟨l,hl,hlmin⟩ := exists_min_image _ (width s) he
  obtain ⟨hne',hl'⟩ := mem_erase.mp hl
  refine ⟨i,hi,l,hl',hne'.symm,hmin l hl',?_⟩
  have h4 := pow_card_le_prod ((bigAtoms s).erase i) (width s) (width s l) hlmin
  rw [hc] at h4
  calc
    _ ≤ width s i * ∏ a ∈ (bigAtoms s).erase i, width s a := Nat.mul_le_mul_left _ h4
    _ = ∏ a ∈ bigAtoms s, width s a := mul_prod_erase _ _ hi
    _ ≤ ∏ a, width s a :=
      prod_le_prod_of_subset_of_one_le (subset_univ _) (fun a _ _ => width_pos s a)
    _ = length s := rfl

theorem choose_prefix (hx : 0 < X) (hy : 2^48 ≤ 4*(X:ℝ)) (hb : FiveBlock ψ X δ t J V P j s) :
    ∃ i ∈ bigAtoms s, ∃ l ∈ bigAtoms s, i ≠ l ∧ width s i ≤ width s l ∧
      width s i * (width s l)^4 ≤ length s ∧ 2*width s i ≤ 4*X ∧
      ∃ k : ℕ, 1 < (2:ℕ)^k ∧ ((2:ℕ)^k)^2 < width s i ∧
        length s ≤ (2^k*width s l)^4 ∧
        2*(width s i:ℝ)*2^k*(width s l:ℝ)^2 < (4*(X:ℝ))^(3/4:ℝ) := by
  obtain ⟨i,hi,l,hl,hne,had,hsize⟩ := shortest_pair hb
  have hu := hb.narrow.flat.product.upper
  have hm : (length s:ℝ) < 4*(X:ℝ) := by exact_mod_cast hu
  have hd : 1 < width s l := by
    have h := (threshold_bounds hx).1.trans_lt (mem_filter.mp hl).2
    exact_mod_cast h
  have h2 : 2 * width s i ≤ 4*X := by
    have hd4 : 2 ≤ (width s l)^4 :=
      hd.trans_le (le_self_pow₀ (show 1 ≤ width s l from width_pos s l) (by decide : (4:ℕ) ≠ 0))
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hd4).trans (hsize.trans hu.le)
  have hpair := hb.pair i hi l hl hne
  rw [threshold, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*(X:ℝ)),
    show (1/8:ℝ)*(↑(3:ℕ):ℝ)=3/8 by norm_num] at hpair
  have hw : mass s {l} = width s l := by simp [mass,width]
  have hsmall : (width s l:ℝ)^4 < (length s:ℝ) := by
    rw [← hw]
    apply hb.gap
    rw [hw]
    exact (atom_widths hx hb.narrow).1 l
  exact ⟨i,hi,l,hl,hne,had,hsize,h2,integer_scales hy (width_pos s i) had hm hsize
    hpair (by exact_mod_cast hsmall)⟩

end HXMS19.Boxes
end
