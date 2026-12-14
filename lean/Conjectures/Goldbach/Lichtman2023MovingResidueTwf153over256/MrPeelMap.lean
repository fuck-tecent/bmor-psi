import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPeelDefs

/-!
The dyadic grouping adapts the R4Tag and R4Modulus arguments in
Goldbach-Proofs, Dyadic2kLitHighModulusGhClosure/Part011.lean (Apache-2.0).
Both right slots now contribute to the smooth part. The first modulus may be even.
-/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangS1
open scoped Classical
namespace MR.Peel

variable {H k : ℕ} {x : Shell}

theorem mask_iff {P : Set ℕ} {n : ℕ} :
    smoothMask P n = 1 ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P := by
  rw [smoothMask_apply]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false zero_ne_one (by assumption)

theorem mask_mul {P : Set ℕ} {s t : ℕ} (hs : smoothMask P s = 1) (ht : smoothMask P t = 1) :
    smoothMask P (s*t) = 1 := by
  rw [mask_iff] at hs ht ⊢
  exact ⟨mul_ne_zero hs.1 ht.1, fun p hp hd =>
    (hp.dvd_mul.mp hd).elim (hs.2 p hp) (ht.2 p hp)⟩

theorem mask_of_dvd {P : Set ℕ} {s d : ℕ} (hd : smoothMask P d = 1) (hs : s ∣ d) :
    smoothMask P s = 1 := by
  rw [mask_iff] at hd ⊢
  exact ⟨ne_zero_of_dvd_ne_zero hd.1 hs, fun p hp hm => hd.2 p hp (hm.trans hs)⟩

theorem rough_odd {r : ℕ} (hH : 2 ∈ r3Primes H) (hr : roughMask (r3Primes H : Set ℕ) r = 1) :
    Odd r := by
  exact Nat.not_even_iff_odd.mp fun he =>
    (mask_iff.mp hr).2 2 Nat.prime_two (even_iff_two_dvd.mp he) hH

abbrev Entry := Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev Slot := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev Tag := ℕ × ℕ × ℕ × ℕ

def src (H : ℕ) (x : Shell) : Finset Entry :=
  (mods H x).sigma fun q => q.divisors.sigma fun u => (q/u).divisors

def keep (H : ℕ) (p : Entry) : Prop :=
  ((r3S H p.2.2 * r3S H (p.1/p.2.1/p.2.2) : ℕ) : ℝ) ≤ r3Y H ∧
    Squarefree (r3T H (p.1/p.2.1/p.2.2))

def kept (H : ℕ) (x : Shell) := (src H x).filter (keep H)

def lift (H : ℕ) (p : Entry) : Slot :=
  let z := p.1/p.2.1/p.2.2
  let d := r3S H p.2.2 * r3S H z
  ⟨p.2.1*d, d, r3S H p.2.2, r3T H p.2.2 * r3T H z, r3T H p.2.2⟩

def down (l : Slot) : Entry :=
  ⟨l.1*l.2.2.2.1, l.1/l.2.1, l.2.2.1*l.2.2.2.2⟩

def tag (l : Slot) : Tag :=
  (r4Dyad l.1, r4Dyad l.2.2.2.1, r4Dyad l.2.2.2.2, r4Dyad (l.2.2.2.1/l.2.2.2.2))

def powers (k : ℕ) := (range (k+1)).image fun i => (2:ℕ)^i

def tags (k : ℕ) := powers k ×ˢ powers k ×ˢ powers k ×ˢ powers k

def slots (H : ℕ) (x : Shell) (T : Tag) : Finset Slot :=
  (bs T.1 x).sigma fun b => (ds H b).sigma fun d => d.divisors.sigma fun _s =>
    (r4Rs H T.2.1).sigma fun r => r.divisors

def live (H : ℕ) (x : Shell) (T : Tag) (l : Slot) : Prop :=
  let r := l.2.2.2.1
  let w := l.2.2.2.2
  l.1*r ∈ mods H x ∧ w ∈ Ico T.2.2.1 (2*T.2.2.1) ∧
    r/w ∈ Ico T.2.2.2 (2*T.2.2.2) ∧ Squarefree (r/w)

def active (H : ℕ) (x : Shell) (T : Tag) := (slots H x T).filter (live H x T)

theorem src_info {q u v : ℕ} (hp : (⟨q,u,v⟩ : Entry) ∈ src H x) :
    q ∈ mods H x ∧ 0 < u ∧ 0 < v ∧ 0 < q/u/v ∧ u*v*(q/u/v) = q := by
  obtain ⟨hq, hu, hv⟩ := (show q ∈ mods H x ∧ u ∈ q.divisors ∧ v ∈ (q/u).divisors by
    simpa only [src, mem_sigma] using hp)
  have h₁ := Nat.pos_of_mem_divisors hu
  have h₂ := Nat.pos_of_mem_divisors hv
  have h₃ := Nat.dvd_of_mem_divisors hv
  have h₄ := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv).2
  exact ⟨hq, h₁, h₂, Nat.div_pos (Nat.le_of_dvd h₄ h₃) h₂, by
    rw [mul_assoc, Nat.mul_div_cancel' h₃, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]⟩

theorem src_of_eq {q u v z : ℕ} (hq : q ∈ mods H x) (hu : 0 < u) (hv : 0 < v)
    (hz : 0 < z) (he : u*v*z = q) :
    (⟨q,u,v⟩ : Entry) ∈ src H x ∧ q/u/v = z := by
  subst q
  rw [mul_assoc] at hq ⊢
  simp only [src, mem_sigma, Nat.mul_div_cancel_left _ hu, Nat.mul_div_cancel_left _ hv]
  exact ⟨⟨hq, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, by positivity⟩,
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, by positivity⟩⟩, trivial⟩

theorem lift_product {q u v : ℕ} (hp : (⟨q,u,v⟩ : Entry) ∈ src H x) :
    u * (r3S H v * r3S H (q/u/v)) * (r3T H v * r3T H (q/u/v)) = q := by
  obtain ⟨_, _, hv, hz, he⟩ := src_info hp
  rw [mul_assoc, mul_mul_mul_comm, (r3_factors H hv).2.2.2.1, (r3_factors H hz).2.2.2.1,
    ← mul_assoc, he]

theorem down_lift {p : Entry} (hp : p ∈ src H x) : down (lift H p) = p := by
  rcases p with ⟨q,u,v⟩
  obtain ⟨_, _, hv, hz, _⟩ := src_info hp
  have hd := Nat.mul_pos (r3_factors H hv).2.1 (r3_factors H hz).2.1
  simp only [down, lift, lift_product hp, Nat.mul_div_cancel _ hd, (r3_factors H hv).2.2.2.1]

private theorem into_active {u s t w z : ℕ} (hH : 2 ∈ r3Primes H)
    (hu : 0 < u) (hsp : 0 < s) (htp : 0 < t) (hwp : 0 < w) (hzp : 0 < z)
    (hs : smoothMask (r3Primes H : Set ℕ) s = 1) (ht : smoothMask (r3Primes H : Set ℕ) t = 1)
    (hw : roughMask (r3Primes H : Set ℕ) w = 1) (hz : roughMask (r3Primes H : Set ℕ) z = 1)
    (hq : u * (s*t) * (w*z) ∈ mods H x) (hy : ((s*t : ℕ) : ℝ) ≤ r3Y H) (hf : Squarefree z) :
    (⟨u*(s*t), s*t, s, w*z, w⟩ : Slot) ∈ active H x (tag ⟨u*(s*t), s*t, s, w*z, w⟩) := by
  have hdp := Nat.mul_pos hsp htp
  have hbp := Nat.mul_pos hu hdp
  have hrp := Nat.mul_pos hwp hzp
  have hrr : roughMask (r3Primes H : Set ℕ) (w*z) = 1 := mask_mul hw hz
  have hb := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hq).2.symm).1
  simp only [active, mem_filter, slots, mem_sigma, bs, ds, live, tag,
    Nat.mul_div_cancel_left _ hwp]
  refine ⟨⟨⟨mem_Ico.mpr (r4_dyad_range hbp).2, hb⟩,
    ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hbp.ne'⟩, hy, mask_mul hs ht⟩,
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hdp.ne'⟩,
    ?_, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hrp.ne'⟩⟩, hq,
    mem_Ico.mpr (r4_dyad_range hwp).2, mem_Ico.mpr (r4_dyad_range hzp).2, hf⟩
  exact mem_filter.mpr ⟨r4_mem_band (rough_odd hH hrr) rfl, hrr⟩

theorem lift_active (hH : 2 ∈ r3Primes H) {p : Entry} (hp : p ∈ kept H x) :
    lift H p ∈ active H x (tag (lift H p)) := by
  have hs : p ∈ src H x := (mem_filter.mp hp).1
  have hk : keep H p := (mem_filter.mp hp).2
  have hi := src_info (q := p.1) (u := p.2.1) (v := p.2.2) hs
  have h₁ := r3_factors H hi.2.2.1
  have h₂ := r3_factors H hi.2.2.2.1
  have he := lift_product (q := p.1) (u := p.2.1) (v := p.2.2) hs
  exact into_active (x := x) hH hi.2.1 h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1
    h₁.2.2.2.2.1 h₂.2.2.2.2.1 h₁.2.2.2.2.2 h₂.2.2.2.2.2
    (by rw [he]; exact hi.1) hk.1 hk.2

theorem dyad_of_box {Q n : ℕ} (hQ : Q ∈ powers k) (hn : n ∈ Ico Q (2*Q)) :
    r4Dyad n = Q := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hQ
  obtain ⟨hl,hh⟩ := mem_Ico.mp hn
  rw [r4Dyad, Nat.log_eq_of_pow_le_of_lt_pow hl (by rwa [pow_succ'])]

theorem dyad_mem {n : ℕ} (hn : n ≤ 2^k) : r4Dyad n ∈ powers k := by
  have hh := Nat.log_mono_right (b := 2) hn
  rw [Nat.log_pow (by decide)] at hh
  exact mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hh), rfl⟩

theorem active_tag {T : Tag} {l : Slot} (ht : T ∈ tags k) (hl : l ∈ active H x T) :
    tag l = T := by
  simp only [tags, mem_product] at ht
  simp only [active, slots, live, bs, r4Rs, r4Band, mem_sigma, mem_filter] at hl
  exact Prod.ext (dyad_of_box ht.1 hl.1.1.1) (Prod.ext hl.1.2.2.2.1.1.2.2
    (Prod.ext (dyad_of_box ht.2.2.1 hl.2.2.1) (dyad_of_box ht.2.2.2 hl.2.2.2.1)))

theorem div_pos {a b : ℕ} (h : a ∈ b.divisors) : 0 < b/a := by
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
    (Nat.dvd_of_mem_divisors h)) (Nat.pos_of_mem_divisors h)

theorem prod_eq {b d s r w : ℕ} (hd : d ∈ b.divisors) (hs : s ∈ d.divisors)
    (hw : w ∈ r.divisors) :
    b/d * (s*w) * (d/s * (r/w)) = b*r := by
  rw [mul_assoc, mul_mul_mul_comm s w, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hw), ← mul_assoc,
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]

theorem recover {T : Tag} {l : Slot} (hl : l ∈ active H x T) :
    down l ∈ kept H x ∧ lift H (down l) = l := by
  rcases l with ⟨b,d,s,r,w⟩
  simp only [active, slots, mem_sigma, mem_filter, live, ds, r4Rs] at hl
  obtain ⟨⟨_, ⟨hd,hy,hd'⟩, hs, ⟨_,hr⟩, hw⟩, hq, _, _, hf⟩ := hl
  have hs' := Nat.dvd_of_mem_divisors hs
  have hw' := Nat.dvd_of_mem_divisors hw
  have h₁ := r3_factor_unique (mask_of_dvd hd' hs') (mask_of_dvd hr hw')
  have h₂ := r3_factor_unique (mask_of_dvd hd' (Nat.div_dvd_of_dvd hs'))
    (mask_of_dvd hr (Nat.div_dvd_of_dvd hw'))
  obtain ⟨hp,he⟩ := src_of_eq hq (div_pos hd)
    (Nat.mul_pos (Nat.pos_of_mem_divisors hs) (Nat.pos_of_mem_divisors hw))
    (Nat.mul_pos (div_pos hs) (div_pos hw)) (prod_eq hd hs hw)
  refine ⟨mem_filter.mpr ⟨hp, ?_⟩, ?_⟩
  · simp only [keep, down, he, h₁.1, h₂.1, h₂.2, Nat.mul_div_cancel' hs']
    exact ⟨hy,hf⟩
  · simp only [lift, down, he, h₁.1, h₁.2, h₂.1, h₂.2, Nat.mul_div_cancel' hs',
      Nat.mul_div_cancel' hw', Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]

theorem tag_mem {l : Slot} {T : Tag} (hD : x.D ≤ (2^k : ℕ)) (hl : l ∈ active H x T) :
    tag l ∈ tags k := by
  rcases l with ⟨b,d,s,r,w⟩
  simp only [active, slots, mem_sigma, mem_filter, live, mods, mem_Ioc] at hl
  obtain ⟨⟨_, _, _, _, hw⟩, ⟨⟨hlo,hhi⟩,_⟩, _⟩ := hl
  have hp := Nat.zero_le _ |>.trans_lt hlo
  have hb := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
  have hr := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')
  have hbr := hhi.trans (Nat.floor_mono hD)
  rw [Nat.floor_natCast] at hbr
  have hbl := (Nat.le_mul_of_pos_right _ hr).trans hbr
  have hrl := (Nat.le_mul_of_pos_left _ hb).trans hbr
  have hw' := Nat.dvd_of_mem_divisors hw
  simp only [tags, mem_product, tag]
  exact ⟨dyad_mem hbl, dyad_mem hrl, dyad_mem ((Nat.le_of_dvd hr hw').trans hrl),
    dyad_mem ((Nat.le_of_dvd hr (Nat.div_dvd_of_dvd hw')).trans hrl)⟩

def term (f g j P : ℕ → ℝ) (p : Entry) : ℝ :=
  f p.2.1 * g p.2.2 * j (p.1/p.2.1/p.2.2) * P p.1

def value (H : ℕ) (x : Shell) (T : Tag) (f g j P : ℕ → ℝ) (l : Slot) : ℝ :=
  let b := l.1
  let d := l.2.1
  let s := l.2.2.1
  let r := l.2.2.2.1
  let w := l.2.2.2.2
  f (b/d) * ((aw T.2.2.1 H x s g w * ak T.2.2.2 H x (d/s) j (r/w)) *
    (if threshold H < b*r then P (b*r) else 0))

def Within (x : Shell) (f g j : ℕ → ℝ) : Prop :=
  ∀ u v z : ℕ, f u ≠ 0 → g v ≠ 0 → j z ≠ 0 → u*v*z ≤ ⌊x.D⌋₊

variable {f g j P : ℕ → ℝ} {T : Tag} {l : Slot}

theorem block_eq_slots (H : ℕ) (x : Shell) (T : Tag) (f g j P : ℕ → ℝ) :
    block H T.1 T.2.1 T.2.2.1 T.2.2.2 x f g j P =
      ∑ l ∈ slots H x T, value H x T f g j P l := by
  simp only [block, slots, sum_sigma, divisorConvolution, value, sum_mul, mul_sum]

theorem value_eq (hl : l ∈ active H x T) :
    value H x T f g j P l = term f g j P (down l) := by
  rcases l with ⟨b,d,s,r,w⟩
  simp only [active, slots, mem_sigma, mem_filter, live, ds, r4Rs, mods] at hl
  obtain ⟨⟨_, ⟨hd,_⟩, hs, ⟨_,hr⟩, hw⟩, ⟨hq,hc⟩, hw', hk', hf⟩ := hl
  have hrd := (Nat.coprime_mul_iff_left.mp hc).2.symm
  have hwd := Nat.dvd_of_mem_divisors hw
  have hkd := Nat.div_dvd_of_dvd hwd
  have ha : PrimeSupport H w ∧ x.L.Coprime w ∧ w ∈ Ico T.2.2.1 (2*T.2.2.1) :=
    ⟨⟨Nat.pos_of_mem_divisors hw, mask_of_dvd hr hwd⟩, hrd.of_dvd_right hwd, hw'⟩
  have hb : PrimeSupport H (r/w) ∧ x.L.Coprime (r/w) ∧
      r/w ∈ Ico T.2.2.2 (2*T.2.2.2) ∧ Squarefree (r/w) :=
    ⟨⟨div_pos hw, mask_of_dvd hr hkd⟩, hrd.of_dvd_right hkd, hk', hf⟩
  have he : b*r / (b/d) / (s*w) = d/s * (r/w) := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_eq_mul_right
      (Nat.mul_pos (div_pos hd) (Nat.mul_pos (Nat.pos_of_mem_divisors hs) (Nat.pos_of_mem_divisors hw)))
      (prod_eq hd hs hw).symm
  simp only [value, term, down, he, aw, ak, ite_eq_left ha, ite_eq_left hb, ite_eq_left (mem_Ioc.mp hq).1,
    mul_assoc]

theorem active_of_value (h : Within x f g j) (hl : l ∈ slots H x T)
    (hv : value H x T f g j P l ≠ 0) : l ∈ active H x T := by
  refine mem_filter.mpr ⟨hl, ?_⟩
  rcases l with ⟨b,d,s,r,w⟩
  simp only [slots, mem_sigma, bs, ds, mem_filter] at hl
  obtain ⟨⟨_,hb⟩, ⟨hd,_⟩, hs, _, hw⟩ := hl
  simp only [value, aw, ak] at hv
  split_ifs at hv with ha hk hlo <;> simp only [zero_mul, mul_zero, ne_eq, not_true_eq_false] at hv
  have hD := h (b/d) (s*w) (d/s*(r/w)) (left_ne_zero_of_mul hv)
    (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hv)))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hv)))
  rw [prod_eq hd hs hw] at hD
  have hr : x.L.Coprime r := by
    have hc := Nat.coprime_mul_iff_right.mpr ⟨ha.2.1,hk.2.1⟩
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hw)] at hc
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hD⟩,
    (Nat.coprime_mul_iff_right.mpr ⟨hb,hr⟩).symm⟩, ha.2.2, hk.2.2⟩

theorem block_eq_active (h : Within x f g j) :
    block H T.1 T.2.1 T.2.2.1 T.2.2.2 x f g j P =
      ∑ l ∈ active H x T, term f g j P (down l) := by
  rw [block_eq_slots H x T]
  have hs : (∑ l ∈ active H x T, value H x T f g j P l) =
      ∑ l ∈ slots H x T, value H x T f g j P l :=
    sum_subset (filter_subset _ _) fun l hl hn => by
      by_contra hv
      exact hn (active_of_value h hl hv)
  rw [← hs]
  exact sum_congr rfl fun _ hl => value_eq hl

theorem block_eq_fiber (hH : 2 ∈ r3Primes H) (h : Within x f g j) (ht : T ∈ tags k) :
    block H T.1 T.2.1 T.2.2.1 T.2.2.2 x f g j P =
      ∑ p ∈ (kept H x).filter (fun p => tag (lift H p) = T), term f g j P p := by
  rw [block_eq_active (T := T) h]
  refine sum_bij' (fun l _ => down l) (fun p _ => lift H p) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact mem_filter.mpr ⟨(recover hl).1, by rw [(recover hl).2, active_tag ht hl]⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    rw [← h₂]
    exact lift_active hH h₁
  · exact fun _ hl => (recover hl).2
  · exact fun _ hp => down_lift (mem_filter.mp (mem_filter.mp hp).1).1
  · exact fun _ _ => rfl

theorem reindex (hD : x.D ≤ (2^k : ℕ)) (hH : 2 ∈ r3Primes (2^k))
    (h : Within x f g j) :
    (∑ p ∈ kept (2^k) x, term f g j P p) =
      ∑ T ∈ tags k, block (2^k) T.1 T.2.1 T.2.2.1 T.2.2.2 x f g j P := by
  have hm (p : Entry) (hp : p ∈ kept (2^k) x) : tag (lift (2^k) p) ∈ tags k :=
    tag_mem hD (lift_active hH hp)
  rw [← sum_fiberwise_of_maps_to hm (term f g j P)]
  exact sum_congr rfl fun _ ht => (block_eq_fiber hH h ht).symm

end MR.Peel
end
