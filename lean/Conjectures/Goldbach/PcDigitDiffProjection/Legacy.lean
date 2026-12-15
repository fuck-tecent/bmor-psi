import Conjectures.Goldbach.PcDigitDiffProjection.Upper

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
open scoped ComplexConjugate
variable {s : Plan} {l j : ℕ} {f : ℕ → ℂ} {z : ℂ}

def corner (s : Plan) (z : ℂ) (j : ℕ) :=
  (s.rim j z).re + ‖s.rim j z‖^2/(1-s.debit j)

theorem corner_zero (h : s.n ≤ j) (z : ℂ) : s.corner z j = 0 := by
  simp [corner,rim_zero h]

theorem offset_eq (hs : s.Fits l) (h : Path.Geometric f z) (hj : j < l) :
    s.offset l (s.strength z) f j =
    s.corner (conj z) j + s.corner z (l-1-j) := by
  rw [offset,residual_phase hs h hj,mul_right_comm,Complex.mul_conj',h.mag,norm_mul,h.mag]
  simp only [Complex.ofReal_one,one_pow,one_mul,diag]
  have := hs.length
  rcases le_or_gt s.n j with ha|ha
  · rw [rim_zero ha,corner_zero ha,debit_zero ha,zero_add,zero_add,zero_add]
    rfl
  have hb : s.n ≤ l-1-j := by omega
  rw [rim_zero hb,corner_zero hb,debit_zero hb,add_zero,add_zero,add_zero]
  rfl

theorem norm_add_real (x : ℝ) (a : ℂ) :
    ‖(x:ℂ)+a‖^2 = x^2+‖a‖^2+2*x*a.re := by
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.re_ofReal_mul,Complex.conj_re,mul_assoc]

theorem corner_bound (h : s.check) (hz : ‖z‖ = 1) (j : ℕ) :
    s.corner z j ≤ s.debit j / (1-s.debit j) + s.burden j * (s.fringe j z).re := by
  rw [corner,rim,norm_add_real,Complex.add_re,Complex.ofReal_re,burden]
  have hp := sub_pos.mpr (debit_lt h j)
  rw [div_mul_eq_mul_div,← add_div,← le_sub_iff_add_le',le_sub_iff_add_le',add_comm,← le_sub_iff_add_le,le_sub_iff_add_le]
  field_simp
  linarith only [s.fringe_sq j hz]

theorem fringe_roll (s : Plan) (z : ℂ) :
    2 * (∑ j ∈ range s.n, s.burden j * (s.fringe j z).re) = s.extra z := by
  simp only [extra,fringe_re,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : (range s.n).filter (fun j => j ≤ i) = range (i+1) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    have := mem_range.mp hi
    omega
  simp only [mul_ite,mul_zero,← sum_filter,he,load]
  rw [← mul_sum,← sum_mul]
  ring

theorem corner_cost (h : s.Fits l) (hz : ‖z‖ = 1) :
    2 * (∑ j ∈ range l, s.corner z j) ≤ s.fee + s.extra z := by
  have hl := h.length
  have he : ∑ j ∈ range l, s.corner z j = ∑ j ∈ range s.n, s.corner z j :=
    (sum_subset (range_mono (show s.n ≤ l by omega)) (fun j _ hj =>
      corner_zero (le_of_not_gt (mt mem_range.mpr hj)) z)).symm
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    corner_bound h.1 hz j) (by norm_num))
  rw [sum_add_distrib,mul_add,fringe_roll,mul_sum]
  simp_rw [← mul_div_assoc]
  exact add_le_add_left (fee_le h.1) _

theorem extra_conj (s : Plan) (z : ℂ) : s.extra (conj z) = s.extra z := by
  simp [extra,osc,← map_pow]

theorem geometric (hs : s.Fits l) (h : Path.Geometric f z) :
    s.spend l f ≤ (l+s.fee) * (1 / factor s.n s.u z) := by
  apply finish hs.1 hs.2 h.unit
  apply le_trans (pay_offset hs _ _)
  have he : ∑ j ∈ range l, s.offset l (s.strength z) f j =
      (∑ j ∈ range l, s.corner (conj z) j) + (∑ j ∈ range l, s.corner z j) := by
    rw [← sum_range_reflect (s.corner z) l,← sum_add_distrib]
    exact sum_congr rfl fun j hj => offset_eq hs h (mem_range.mp hj)
  rw [he]
  have hc := corner_cost hs (show ‖conj z‖ = 1 by rw [RCLike.norm_conj,h.unit])
  rw [extra_conj] at hc
  simp only [h.mag,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith only [hc,corner_cost hs h.unit]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Strip
noncomputable section
open Finset
variable {p : Site} {b d j y : ℕ} {z : Key}

def sid (p : Site) (d : ℕ) (z : Key) := Nat.mod (z.2.2 + d - Nat.mod p.s d) d
def sign (z : Key) := decide (z.1 < 0)
def index (p : Site) (d : ℕ) (z : Key) := (sid p d z,sign z)

theorem sid_lab (hp : Regular p b d) {x y : ℕ} (hy : y ∈ p.right) :
    sid p d (p.lab d x y) = which p d y := by
  rw [Site.right,ite_eq_right hp.free,mem_Ico] at hy
  rw [sid,which,Site.lab,ite_eq_right hp.free]
  change (y % d+d-p.s % d) % d = (y-p.s) % d
  rcases hp.step with e|e <;> subst d <;> omega

theorem sid_mem (hp : Regular p b d) (hz : z ∈ p.labels d) : sid p d z ∈ range d := by
  obtain ⟨x,hx,y,hy,rfl⟩ := labelled hz
  rw [sid_lab hp hy]
  exact (coord hp hy).1

theorem index_inj (hp : Regular p b d) (j : ℕ) :
    Set.InjOn (index p d) ↑(Frame.group p b d j) := by
  intro z hz w hw he
  obtain ⟨hz,hj⟩ := mem_filter.mp hz
  obtain ⟨hw,hk⟩ := mem_filter.mp hw
  have h₁ := (Frame.coded hp.good hp.free hz).2
  have h₂ := (Frame.coded hp.good hp.free hw).2
  rw [hj] at h₁
  rw [hk] at h₂
  rw [index,index,Prod.mk.injEq] at he
  have hx : z.1 = w.1 := by
    have hh : z.1 < 0 ↔ w.1 < 0 := by simpa [sign] using he.2
    split at h₁ <;> split at h₂ <;> omega
  obtain ⟨x,hxx,y,hyy,rfl⟩ := labelled hz
  obtain ⟨u,hu,v,hv,rfl⟩ := labelled hw
  have hy := he.1
  rw [sid_lab hp hyy,sid_lab hp hv] at hy
  simp only [Site.right,ite_eq_right hp.free,mem_Ico] at hyy hv
  simp only [Site.lab,ite_eq_right hp.free,Prod.mk.injEq] at hx ⊢
  change (y-p.s) % d = (v-p.s) % d at hy
  change (x:ℤ)-y=(u:ℤ)-v ∧ x % d = u % d ∧ y % d = v % d
  rcases hp.step with e|e <;> subst d <;> omega

theorem piece_iff (hp : Regular p b d) (hz : z ∈ p.labels d) (hy : y ∈ p.right) :
    y ∈ p.pieces d z ↔ which p d y = sid p d z ∧
      (p.s:ℤ) ≤ z.1+y ∧ z.1+y < (p.s:ℤ)+p.m := by
  constructor
  · intro h
    obtain ⟨_,x,hx,rfl⟩ := mem_filter.mp h
    rw [sid_lab hp hy,Site.lab,ite_eq_right hp.free]
    simp only [Site.left,ite_eq_right hp.free,mem_Ico] at hx
    simp only [true_and]
    omega
  rintro ⟨hr,hl,hu⟩
  obtain ⟨x,hx,v,hv,rfl⟩ := labelled hz
  rw [sid_lab hp hv] at hr
  simp only [Site.lab,ite_eq_right hp.free] at hl hu
  apply mem_filter.mpr
  refine ⟨hy,(x+y)-v,?_,?_⟩
  · rw [Site.left,ite_eq_right hp.free,mem_Ico]
    omega
  simp only [Site.right,ite_eq_right hp.free,mem_Ico] at hy hv
  simp only [Site.lab,ite_eq_right hp.free,Prod.mk.injEq]
  change (y-p.s) % d = (v-p.s) % d at hr
  change (↑(x+y-v:ℕ):ℤ)-y=(x:ℤ)-v ∧ (x+y-v) % d = x % d ∧ y % d = v % d
  rcases hp.step with e|e <;> subst d <;> omega

end
end DigitCover.Strip

namespace DigitCover.Strip
noncomputable section
open Finset
variable {p : Site} {b d j i r : ℕ} {z : Key}

def sector (m b d j r : ℕ) (v : Bool) :=
  if v then Ico (hi m b d r j) (len d r m) else range (lo m d r j)

theorem sector_sub (hp : Regular p b d) (j : ℕ) (hr : r ∈ range d) (v : Bool) :
    sector p.m b d j r v ⊆ range (len d r p.m) := by
  unfold sector
  split
  · exact fun _ hh => mem_range.mpr (mem_Ico.mp hh).2
  obtain ⟨hu,hl,_⟩ := bounds hp hr j
  exact range_mono (hu.trans hl)

theorem sector_iff (hp : Regular p b d) (hz : z ∈ Frame.group p b d j)
    (hr : r = sid p d z) (hi' : i ∈ range (len d r p.m)) :
    i ∈ sector p.m b d j r (sign z) ↔ pt p d r i ∈ p.pieces d z := by
  obtain ⟨hz',hj⟩ := mem_filter.mp hz
  have h₁ := (Frame.coded hp.good hp.free hz').2
  rw [hj] at h₁
  have hh : r ∈ range d := hr.symm ▸ sid_mem hp hz'
  have h₀ := (len_iff hp.step).mp (mem_range.mp hi')
  have hv := (pt_pos p hp.step hh i).1
  rw [piece_iff hp hz' (pt_mem hp hi'), hv,and_iff_right hr]
  simp only [sector,sign,decide_eq_true_eq]
  rw [mem_range] at hi'
  by_cases he : z.1 < 0
  · rw [ite_eq_left he] at h₁
    rw [ite_eq_left he,mem_Ico,and_iff_left hi',hi,min_le_iff,
      or_iff_right (by omega : ¬ len d r p.m ≤ i),← not_lt, len_iff hp.step]
    unfold pt
    omega
  rw [ite_eq_right he] at h₁
  rw [ite_eq_right he,mem_range,lo,len_iff hp.step]
  unfold pt
  omega

theorem pieces_image (hp : Regular p b d) (hz : z ∈ Frame.group p b d j) :
    p.pieces d z = (sector p.m b d j (sid p d z) (sign z)).image (pt p d (sid p d z)) := by
  have hz' := (mem_filter.mp hz).1
  ext y
  constructor
  · intro hy
    have hy' : y ∈ p.right := (mem_filter.mp hy).1
    obtain ⟨_,hi',he⟩ := coord hp hy'
    have hr := ((piece_iff hp hz' hy').mp hy).1
    rw [hr] at hi' he
    exact mem_image.mpr ⟨pos p d y,(sector_iff hp hz rfl hi').mpr (by rwa [he]),he⟩
  intro hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have h := sector_sub hp j (sid_mem hp hz') (sign z) hi
  exact (sector_iff hp hz rfl h).mp hi

def score (p : Site) (b d j : ℕ) (f : ℕ → ℂ) (t : ℕ × Bool) :=
  Path.cell (sector p.m b d j t.1 t.2) (fun i => f (pt p d t.1 i))

theorem cell_eq (hp : Regular p b d) (hz : z ∈ Frame.group p b d j)
    (f : ℕ → ℂ) :
    Path.cell (p.pieces d z) f = score p b d j f (index p d z) := by
  simp only [score,index,Path.cell,pieces_image hp hz]
  rw [sum_image (pt_inj p hp.step _).injOn,card_image_of_injective _ (pt_inj p hp.step _)]

theorem control (hp : Regular p b d) (j : ℕ) :
    Frame.controls (stage p d) p d (Frame.group p b d j) := by
  intro f
  apply le_trans (b:=∑ t ∈ range d ×ˢ (univ : Finset Bool), score p b d j f t)
  · apply sum_le_sum_of_injOn (index p d) (index_inj hp j)
    · exact image_subset_iff.mpr fun z hz => mem_product.mpr
        ⟨sid_mem hp (mem_filter.mp hz).1, mem_univ _⟩
    · exact fun z hz => (cell_eq hp hz f).le
    · intro t _ _
      unfold score Path.cell
      positivity
  rw [total_eq hp,sum_product]
  apply sum_le_sum
  intro r hr
  obtain ⟨ht,hu,hgap⟩ := bounds hp hr j
  have hl : 0 < len d r p.m := lt_of_lt_of_le (by decide) (len_lo hp hr)
  simpa only [Fintype.sum_bool,score,sector,ite_true,Bool.false_eq_true,ite_false,
    Path.cut,add_comm] using Path.cut_le hl ht hu hgap (fun i => f (pt p d r i))

end
end DigitCover.Strip

namespace DigitCover.Abacus
noncomputable section
open Finset Strip
variable {s : Plan} {p : Site} {b d r m : ℕ}

structure Suitable (s : Plan) (b d m : ℕ) : Prop where
  good : s.check
  pos : 0 < s.lower
  lower : s.lower ≤ b
  upper : b ≤ s.upper
  width : ∀ r ∈ range d, s.width ≤ len d r m
  space : m+d*s.gap ≤ b
  pay : ∀ r ∈ range d, (len d r m:ℝ)+s.fee ≤
    (len d r m:ℝ) * ((m:ℝ)/b) * (1+s.coeff*(b:ℝ)⁻¹)

theorem Suitable.fits (h : Suitable s b d m) (hr : r ∈ range d) :
    s.Fits (len d r m) := ⟨h.good,h.width r hr⟩

theorem choose_plan {g : ℕ} {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hs : s.check)
    (hp : 0 < s.lower) (hl : s.lower ≤ b) (hu : b ≤ s.upper)
    (hw : ∀ r ∈ range d, s.width ≤ len d r m)
    (hsp : m+d*s.gap ≤ b) (hg : b ≤ m+g) (hm : (b:ℝ) ≤ a*m)
    (hsize : ∀ r ∈ range d, (b:ℝ) ≤ v*len d r m)
    (hfee : (g+s.fee*v)*a ≤ s.coeff) : Suitable s b d m := by
  refine ⟨hs,hp,hl,hu,hw,hsp,?_⟩
  intro r hr
  have hb := hp.trans_le hl
  have hh : 0 < (b:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := pos_of_mul_pos_right (hh.trans_le hm) ha.le
  have h₁ : 0 < len d r m := hs.1.trans_le (hw _ hr)
  have he : (b:ℝ) / len d r m ≤ v := (div_le_iff₀ (by positivity)).mpr (hsize _ hr)
  apply Plan.cover hb (by exact_mod_cast hm') h₁
  have hj := mul_le_mul_of_nonneg_right hfee (show 0 ≤ (m:ℝ)/b by positivity)
  have hk : 0 ≤ (g:ℝ)+s.fee*v := add_nonneg (by positivity) (mul_nonneg s.fee_nn hv.le)
  have hi : 1 ≤ a*((m:ℝ)/b) := by rw [← mul_div_assoc]; exact (one_le_div hh).mpr hm
  have hd : (b:ℝ) ≤ m+g := by exact_mod_cast hg
  linarith only [hd,hj,mul_le_mul_of_nonneg_left he s.fee_nn,mul_le_mul_of_nonneg_left hi hk]

theorem suitable_exists (hp : Regular p b d) (h : b < 1400)
    (hd : d = 1 ∨ 333 ≤ b) (he : d = 2 → p.m = b-2 ∨ p.m = b) :
    ∃ s : Plan, s.valid ∧ Suitable s b d p.m := by
  have ht := hp.top
  have hb := hp.size
  have hw := hp.small h
  have hstep := hp.step
  rcases hstep with rfl|rfl
  · by_cases h₁ : 401 ≤ b
    · refine ⟨plan20,validated20,choose_plan (g:=2) (a:=401/399) (v:=401/399) (by norm_num)
        (by norm_num) validated20.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
      · change 401 ≤ b; omega
      · change b ≤ 1400; omega
      · intro r hr; change 200 ≤ len 1 r p.m; rw [mem_range] at hr; unfold len; omega
      · change p.m + 1 * 0 ≤ b; omega
      · have hx : 399*(b:ℝ) ≤ 401*p.m := by exact_mod_cast (show 399*b ≤ 401*p.m by omega)
        linarith only [hx]
      · intro r hr
        have hx : 399*(b:ℝ) ≤ 401*len 1 r p.m := by
          exact_mod_cast (show 399*b ≤ 401*len 1 r p.m by rw [mem_range] at hr; unfold len; omega)
        linarith only [hx]
      · norm_num [Plan.coeff,Plan.fee,plan20]
    rcases (show p.m = b ∨ p.m = b-1 ∨ p.m = b-2 by omega) with h₂|h₂|h₂
    · refine ⟨plan10,validated10,choose_plan (g:=0) (a:=100/100) (v:=100/100) (by norm_num)
        (by norm_num) validated10.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
      · change 100 ≤ b; omega
      · change b ≤ 420; omega
      · intro r hr; change 100 ≤ len 1 r p.m; rw [mem_range] at hr; unfold len; omega
      · change p.m + 1 * 0 ≤ b; omega
      · have hx : 100*(b:ℝ) ≤ 100*p.m := by exact_mod_cast (show 100*b ≤ 100*p.m by omega)
        linarith only [hx]
      · intro r hr
        have hx : 100*(b:ℝ) ≤ 100*len 1 r p.m := by
          exact_mod_cast (show 100*b ≤ 100*len 1 r p.m by rw [mem_range] at hr; unfold len; omega)
        linarith only [hx]
      · norm_num [Plan.coeff,Plan.fee,plan10]
    · refine ⟨plan11,validated11,choose_plan (g:=1) (a:=100/99) (v:=100/99) (by norm_num)
        (by norm_num) validated11.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
      · change 100 ≤ b; omega
      · change b ≤ 420; omega
      · intro r hr; change 99 ≤ len 1 r p.m; rw [mem_range] at hr; unfold len; omega
      · change p.m + 1 * 1 ≤ b; omega
      · have hx : 99*(b:ℝ) ≤ 100*p.m := by exact_mod_cast (show 99*b ≤ 100*p.m by omega)
        linarith only [hx]
      · intro r hr
        have hx : 99*(b:ℝ) ≤ 100*len 1 r p.m := by
          exact_mod_cast (show 99*b ≤ 100*len 1 r p.m by rw [mem_range] at hr; unfold len; omega)
        linarith only [hx]
      · norm_num [Plan.coeff,Plan.fee,plan11]
    · refine ⟨plan12,validated12,choose_plan (g:=2) (a:=100/98) (v:=100/98) (by norm_num)
        (by norm_num) validated12.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
      · change 100 ≤ b; omega
      · change b ≤ 420; omega
      · intro r hr; change 98 ≤ len 1 r p.m; rw [mem_range] at hr; unfold len; omega
      · change p.m + 1 * 2 ≤ b; omega
      · have hx : 98*(b:ℝ) ≤ 100*p.m := by exact_mod_cast (show 98*b ≤ 100*p.m by omega)
        linarith only [hx]
      · intro r hr
        have hx : 98*(b:ℝ) ≤ 100*len 1 r p.m := by
          exact_mod_cast (show 98*b ≤ 100*len 1 r p.m by rw [mem_range] at hr; unfold len; omega)
        linarith only [hx]
      · norm_num [Plan.coeff,Plan.fee,plan12]
  by_cases hm : b ≤ 405
  · rcases he rfl with h₂|h₂
    · refine ⟨plan32,validated32,choose_plan (g:=2) (a:=333/331) (v:=333/165) (by norm_num)
        (by norm_num) validated32.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
      · change 333 ≤ b; omega
      · change b ≤ 405; omega
      · intro r hr; change 165 ≤ len 2 r p.m; rw [mem_range] at hr; unfold len; omega
      · change p.m + 2 * 1 ≤ b; omega
      · have hx : 331*(b:ℝ) ≤ 333*p.m := by exact_mod_cast (show 331*b ≤ 333*p.m by omega)
        linarith only [hx]
      · intro r hr
        have hx : 165*(b:ℝ) ≤ 333*len 2 r p.m := by
          exact_mod_cast (show 165*b ≤ 333*len 2 r p.m by rw [mem_range] at hr; unfold len; omega)
        linarith only [hx]
      · norm_num [Plan.coeff,Plan.fee,plan32]
    · refine ⟨plan30,validated30,choose_plan (g:=0) (a:=333/333) (v:=333/166) (by norm_num)
        (by norm_num) validated30.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
      · change 333 ≤ b; omega
      · change b ≤ 405; omega
      · intro r hr; change 166 ≤ len 2 r p.m; rw [mem_range] at hr; unfold len; omega
      · change p.m + 2 * 0 ≤ b; omega
      · have hx : 333*(b:ℝ) ≤ 333*p.m := by exact_mod_cast (show 333*b ≤ 333*p.m by omega)
        linarith only [hx]
      · intro r hr
        have hx : 166*(b:ℝ) ≤ 333*len 2 r p.m := by
          exact_mod_cast (show 166*b ≤ 333*len 2 r p.m by rw [mem_range] at hr; unfold len; omega)
        linarith only [hx]
      · norm_num [Plan.coeff,Plan.fee,plan30]
  rcases he rfl with h₂|h₂
  · refine ⟨plan22,validated22,choose_plan (g:=2) (a:=401/399) (v:=401/199) (by norm_num)
      (by norm_num) validated22.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
    · change 401 ≤ b; omega
    · change b ≤ 1400; omega
    · intro r hr; change 199 ≤ len 2 r p.m; rw [mem_range] at hr; unfold len; omega
    · change p.m + 2 * 1 ≤ b; omega
    · have hx : 399*(b:ℝ) ≤ 401*p.m := by exact_mod_cast (show 399*b ≤ 401*p.m by omega)
      linarith only [hx]
    · intro r hr
      have hx : 199*(b:ℝ) ≤ 401*len 2 r p.m := by
        exact_mod_cast (show 199*b ≤ 401*len 2 r p.m by rw [mem_range] at hr; unfold len; omega)
      linarith only [hx]
    · norm_num [Plan.coeff,Plan.fee,plan22]
  · refine ⟨plan20,validated20,choose_plan (g:=0) (a:=401/401) (v:=401/200) (by norm_num)
      (by norm_num) validated20.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
    · change 401 ≤ b; omega
    · change b ≤ 1400; omega
    · intro r hr; change 200 ≤ len 2 r p.m; rw [mem_range] at hr; unfold len; omega
    · change p.m + 2 * 0 ≤ b; omega
    · have hx : 401*(b:ℝ) ≤ 401*p.m := by exact_mod_cast (show 401*b ≤ 401*p.m by omega)
      linarith only [hx]
    · intro r hr
      have hx : 200*(b:ℝ) ≤ 401*len 2 r p.m := by
        exact_mod_cast (show 200*b ≤ 401*len 2 r p.m by rw [mem_range] at hr; unfold len; omega)
      linarith only [hx]
    · norm_num [Plan.coeff,Plan.fee,plan20]

end
end DigitCover.Abacus

namespace DigitCover.Abacus
noncomputable section
open Finset DigitCover.Strip
open scoped ComplexConjugate
variable {p : Site} {b d r : ℕ} {s : Plan}

abbrev Slot := Σ _ : ℕ, Plan.Node
def bank (s : Plan) (p : Site) (d : ℕ) : Stage ℕ Slot where
  inputs := p.right
  outputs := (range d).sigma fun r => (s.net (len d r p.m)).outputs
  charge y := y
  coef y k := if which p d y = k.1 then
    s.aux (len d k.1 p.m) (pos p d y) k.2 else 0
  fee _ := 0

theorem bank_row (hp : Regular p b d) (s : Plan) (f : ℕ → ℂ) (hr : r ∈ range d)
    (k : Plan.Node) :
    Frame.row (bank s p d) f ⟨r,k⟩ =
      ∑ i ∈ range (len d r p.m), f (pt p d r i) * s.aux (len d r p.m) i k := by
  rw [Frame.row,show (bank s p d).inputs = p.right from rfl,expand hp,sum_eq_single_of_mem _ hr]
  · apply sum_congr rfl
    intro i _
    have hh := pt_pos p hp.step hr i
    simp only [bank,hh.1,hh.2,ite_true]
  intro u hu hne
  apply sum_eq_zero
  intro i _
  simp only [bank,(pt_pos p hp.step hu i).1,ite_eq_right hne,mul_zero]

theorem bank_total (hp : Regular p b d) (s : Plan) (f : ℕ → ℂ) :
    ∑ k ∈ (bank s p d).outputs, ‖Frame.row (bank s p d) f k‖^2 =
      ∑ r ∈ range d, s.spend (len d r p.m) (fun i => f (pt p d r i)) := by
  rw [show (bank s p d).outputs =
    (range d).sigma (fun r => (s.net (len d r p.m)).outputs) from rfl,sum_sigma]
  apply sum_congr rfl
  intro r hr
  simp only [Plan.spend_eq,bank_row hp s f hr]

theorem bank_full (hp : Regular p b d) (hs : Suitable s b d p.m) : Frame.full (bank s p d) := by
  intro f hf y hy
  obtain ⟨hr,hi,he⟩ := coord hp hy
  have hu := Plan.inverse_full (hs.fits hr) (fun j => f (pt p d (which p d y) j))
    (fun k hk => (bank_row hp s f hr k).symm.trans
      (hf ⟨_,k⟩ (mem_sigma.mpr ⟨hr,hk⟩))) (pos p d y) hi
  rwa [he] at hu

theorem bank_gram (hp : Regular p b d) (hs : Suitable s b d p.m) : positiveGram (bank s p d) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have hr := (coord hp hx).1
  rw [gram,show (bank s p d).outputs =
    (range d).sigma (fun r => (s.net (len d r p.m)).outputs) from rfl,
    sum_sigma,sum_eq_single_of_mem _ hr]
  · by_cases hxy : which p d y = which p d x
    · simp only [bank,hxy,ite_true]
      exact Plan.positive (hs.fits hr) (coord hp hx).2.1 _
    simp [bank,hxy]
  intro r _ hn
  simp [bank,Ne.symm hn]

theorem gap_bound (hp : Regular p b d) (hs : Suitable s b d p.m)
    (hr : r ∈ range d) (j : ℕ) :
    lo p.m d r j = 0 ∨ len d r p.m ≤ hi p.m b d r j ∨
    lo p.m d r j + s.gap ≤ hi p.m b d r j := by
  have := hs.space
  rw [mem_range] at hr
  unfold hi lo len
  rcases hp.step with e|e <;> subst d <;> omega

theorem bank_control (hp : Regular p b d) (hs : Suitable s b d p.m) (j : ℕ) :
    Frame.controls (bank s p d) p d (Frame.group p b d j) := by
  intro f
  apply le_trans (b:=∑ t ∈ range d ×ˢ (univ : Finset Bool), score p b d j f t)
  · apply sum_le_sum_of_injOn (index p d) (index_inj hp j)
    · exact image_subset_iff.mpr fun z hz => mem_product.mpr
        ⟨sid_mem hp (mem_filter.mp hz).1,mem_univ _⟩
    · exact fun z hz => (cell_eq hp hz f).le
    · intro t _ _
      unfold score Path.cell
      positivity
  rw [bank_total hp,sum_product]
  apply sum_le_sum
  intro r hr
  obtain ⟨ht,hu,_⟩ := bounds hp hr j
  simpa only [Fintype.sum_bool,score,sector,ite_true,Bool.false_eq_true,ite_false,
    Path.cut,add_comm] using Plan.cut_paid (hs.fits hr) ht hu (gap_bound hp hs hr j)
      (fun i => f (pt p d r i))

end
end DigitCover.Abacus

namespace DigitCover.Abacus
noncomputable section
open Finset DigitCover.Strip
variable {p : Site} {b d r : ℕ} {s : Plan}

def feeAt (s : Plan) (b j : ℕ) :=
  (1+s.coeff*(b:ℝ)⁻¹) * (1 / factor s.n s.u (root b j))

theorem local_bound (hp : Regular p b d) (hs : Suitable s b d p.m) (hr : r ∈ range d)
    (i : ℕ) :
    s.spend (len d r p.m) (series p b d i r) ≤
      (len d r p.m:ℝ) * ((p.m:ℝ)/b) * feeAt s b (ix b d i) := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  have he : ‖root b (ix b d i)‖ = 1 := e_norm' _
  apply (Plan.geometric (hs.fits hr) (is_geom hb p d i r)).trans
  rw [feeAt,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs.pay r hr)
    (one_div_nonneg.mpr (factor_pos he _ _).le)

theorem row_bound (hp : Regular p b d) (hs : Suitable s b d p.m) (i : ℕ) :
    b * ∑ k ∈ (bank s p d).outputs, ‖∑ y ∈ p.right, tone b i y * (bank s p d).coef y k‖^2 ≤
      ((p.m:ℝ)*p.m) * feeAt s b (ix b d i) := by
  change (b:ℝ) * ∑ k ∈ (bank s p d).outputs,
    ‖Frame.row (bank s p d) (fun y => tone b i y) k‖^2 ≤ _
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  rw [bank_total hp]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr =>
    local_bound hp hs hr i)) (Nat.cast_nonneg _))
  rw [← sum_mul,← sum_mul,← Nat.cast_sum,Strip.widths hp]
  exact le_of_eq (by field_simp)

theorem bank_price (hv : s.valid) (hp : Regular p b d) (hc : b.Coprime d) (hs : Suitable s b d p.m) :
    (b:ℝ)^15 * testPrice b 15 (bank s p d) ≤
      ((p.left.card:ℝ)*p.right.card)^15 * (b:ℝ)^(484/1000:ℝ) := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  simp only [Site.left,Site.right,ite_eq_right hp.free,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [testPrice,mul_sum]
  apply le_trans (b:=∑ i ∈ range b, ((p.m:ℝ)*p.m)^15 * (feeAt s b (ix b d i))^15)
  · apply sum_le_sum
    intro i _
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (row_bound hp hs i) _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_image (f:=fun j => (feeAt s b j)^15) (inj hc)]
  apply le_trans (b:=∑ j ∈ range b, (feeAt s b j)^15)
  · apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (ix_lt hb d i))
    intro j _ _
    have hh := s.coeff_nn
    have ht := factor_pos (show ‖root b j‖ = 1 from e_norm' _) s.n s.u
    unfold feeAt
    positivity
  simp only [feeAt,mul_pow,← mul_sum]
  exact Plan.tariff hv hs.pos hs.lower hs.upper

theorem get (hp : Regular p b d) (hc : b.Coprime d) (h : b < 1400)
    (hd : d = 1 ∨ 333 ≤ b) (he : d = 2 → p.m = b-2 ∨ p.m = b) :
    ∃ c : Channel Slot, c.Admissible p b d 15 ∧ tariff b 15 c p := by
  obtain ⟨s,hv,hs⟩ := suitable_exists hp h hd he
  exact Frame.admissible (hs.pos.trans_le hs.lower) (by decide) hp.good hp.free rfl rfl
    (bank_full hp hs) (bank_gram hp hs) (fun j _ => bank_control hp hs j) (bank_price hv hp hc hs)

end
end DigitCover.Abacus

namespace DigitCover.Abacus.Precise
open Finset Real
noncomputable section
theorem ratio {c t : ℕ} (hc : t < c) (v : ℝ) (hv : v ≤ t) (f : ℝ)
    (he : (c:ℝ) - v = 10000 * f) :
    0 < (distance c t:ℝ) ∧
    (1/f)^25 ≤ (10000:ℝ)^25 * (part (c:ℝ) v 6)^25 / (distance c t:ℝ)^25 := by
  have hlt : (t:ℝ) < c := by exact_mod_cast hc
  have hp : 0 < f := by linarith only [he,hv,hlt]
  have hpow := Nat.pow_lt_pow_left hc (show (7:ℕ) ≠ 0 by decide)
  have hd : 0 < (distance c t:ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hpow
  refine ⟨hd,?_⟩
  rw [← mul_pow,← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hp hd,one_mul,mul_right_comm,← he,part_mul,distance,
    Nat.cast_sub hpow.le,Nat.cast_pow,Nat.cast_pow]
  exact sub_le_sub_left ((by norm_num : Odd 7).pow_le_pow.mpr hv) _
variable {b k p n : ℕ} {u : ℕ → ℕ}

def radix := 2^2300
def mass (n : ℕ) (u : ℕ → ℕ) := (part (denom n u) (budget n u) 6)^25
def normer (n : ℕ) (u : ℕ → ℕ) := distance (denom n u) (budget n u)
def value (n : ℕ) (u : ℕ → ℕ) :=
  (part (denom n u * radix^n) (package radix n u) 6)^25
def toll (n : ℕ) (u : ℕ → ℕ) (k : ℕ) :=
  charge radix (n*6*25) (mass n u) (value n u) k
def Certificate (n : ℕ) (u : ℕ → ℕ) (k p : ℕ) :=
  mass n u < radix-1 ∧ 1000000 * 10000^25 * toll n u k ≤ p * normer n u ^25

theorem less (n : ℕ) (u : ℕ → ℕ) : budget n u < denom n u := by
  rw [denom]
  omega

def trial (n : ℕ) (u : ℕ → ℕ) (z : ℂ) := part (denom n u:ℝ) (cosine n u z) 6

theorem trial_sum (hb : 0 < b) (hk : k ≤ b) (hh : mass n u < radix-1) :
    ∑ j ∈ range b, (trial n u (root b j))^25 ≤ b * (toll n u k:ℝ) := by
  have h := tally hb hk ((part_code (wave_code radix n u) (denom n u) 6).pow 25) hh
  simp only [waves_real,pc,← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.ofReal_re] at h
  exact h

theorem factor_sum (hb : 0 < b) (hk : k ≤ b) (hh : Certificate n u k p) :
    ∑ j ∈ range b, (1/factor n u (root b j))^25 ≤ b * ((p:ℝ)/1000000) := by
  have hc (j : ℕ) := ratio (less n u) _ (cos_bound (show ‖root b j‖ = 1 from e_norm' _) n u)
    _ (gap n u (root b j))
  apply le_trans (sum_le_sum (s:=range b) (fun j _ => (hc j).2))
  change ∑ j ∈ range b, (10000:ℝ)^25 * (trial n u (root b j))^25 / (normer n u:ℝ)^25 ≤ _
  have hp : 0 < (normer n u:ℝ) := (hc 0).1
  rw [← sum_div,← mul_sum]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (trial_sum hb hk hh.1) (by norm_num)) (by positivity)).trans
  rw [mul_left_comm, mul_div_assoc,← mul_div_assoc]
  have h : 1000000 * (10000:ℝ)^25 * toll n u k ≤ p * (normer n u:ℝ)^25 := by
    exact_mod_cast hh.2
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]
end


def full : Plan :=
  ⟨[42,21,13,10,8,7,6,5,4,4,4,3,3,3,3,3,2,3,10],
    [420,210,128,97,77,66,56,46,37,36,36,26,26,26,26,25,17,25,84],
    0,129,259,333,4471,8978,22576,[]⟩

def short : Plan :=
  ⟨[73,16,15,11,10,7,6,5,4,5,1,3,3,4,3,2,2,0,5,2,1,2,0,6],
    [730,160,149,108,97,67,57,47,37,46,9,27,26,35,26,17,17,0,42,16,8,16,0,48],
    1,128,259,333,4314,10813,20283,[15,36,48,54,55,57,55,55,53,49,50,48,45,39,36,32,30,30,21,18,16,12,11,0]⟩

def cert (s : Plan) := Certificate s.n s.u s.lower s.avg

theorem full_check : full.check := by
  unfold Plan.check
  decide +kernel

theorem full_cert : cert full := by
  unfold cert Certificate
  decide +kernel

theorem short_check : short.check := by
  unfold Plan.check
  decide +kernel

theorem short_cert : cert short := by
  unfold cert Certificate
  decide +kernel

end DigitCover.Abacus.Precise

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset Real
variable (s : Plan)
def hi_endpoint (x : ℝ) :=
  s.rate^(1/25:ℝ) * (1+s.coeff*x) ≤ x^(15/725:ℝ)
def hi_uniform := s.hi_endpoint (s.lower:ℝ)⁻¹ ∧ s.hi_endpoint (s.upper:ℝ)⁻¹
def hi_valid := s.check ∧ Precise.cert s ∧ s.hi_uniform

theorem hi_endpoint_of {x : ℝ} (hx : 0 < x)
    (h : s.rate^29 * (1+s.coeff*x)^725 ≤ x^15) : s.hi_endpoint x := by
  have hr := s.rate_nn
  have hc := s.coeff_nn
  unfold hi_endpoint
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 725 ≠ 0)).mp
  rw [mul_pow,← rpow_mul_natCast hr,← rpow_mul_natCast hx.le,
    show (1/25:ℝ)*↑(725:ℕ)=↑(29:ℕ) by norm_num,
    show (15/725:ℝ)*↑(725:ℕ)=↑(15:ℕ) by norm_num,rpow_natCast,rpow_natCast]
  exact h

theorem hi_between {a b x : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ b)
    (h : s.hi_endpoint a) (h' : s.hi_endpoint b) : s.hi_endpoint x := by
  rcases eq_or_lt_of_le (hl.trans hu) with he|he
  · rwa [le_antisymm hl (hu.trans he.ge)] at h
  let r := (x-a)/(b-a)
  have hp : 0 < b-a := by linarith only [he]
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hp.le
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hu' := (concaveOn_rpow (by norm_num : 0 ≤ (15/725:ℝ)) (by norm_num)).2
    (show a ∈ Set.Ici 0 from ha) (show b ∈ Set.Ici 0 from ha.trans he.le) hr' hr (by ring)
  have hz : (1-r)*a+r*b = x := by unfold r; field_simp; ring
  simp only [smul_eq_mul,hz] at hu'
  apply le_trans _ hu'
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h hr')
    (mul_le_mul_of_nonneg_left h' hr))
  rw [← hz]
  exact le_of_eq (by ring)

theorem hi_at_base {b : ℕ} (h : s.hi_uniform) (hp : 0 < s.lower)
    (hl : s.lower ≤ b) (hu : b ≤ s.upper) : s.hi_endpoint (b:ℝ)⁻¹ := by
  have h₁ : 0 < (s.lower:ℝ) := by exact_mod_cast hp
  have h₂ : (s.lower:ℝ) ≤ b := by exact_mod_cast hl
  have h₃ : (b:ℝ) ≤ s.upper := by exact_mod_cast hu
  exact s.hi_between (by positivity) (by simpa using one_div_le_one_div_of_le (h₁.trans_le h₂) h₃) (by simpa using one_div_le_one_div_of_le h₁ h₂) h.2 h.1

theorem hi_expense {b : ℕ} (hb : 1 ≤ b) (h : s.hi_endpoint (b:ℝ)⁻¹) :
    (1+s.coeff*(b:ℝ)⁻¹)^25 * (b * s.rate) ≤ (b:ℝ)^(14/29:ℝ) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hc := s.coeff_nn
  have hr := s.rate_nn
  have he := pow_le_pow_left₀ (by positivity) h 25
  rw [mul_pow,← rpow_mul_natCast hr,← rpow_mul_natCast (by positivity : 0 ≤ (b:ℝ)⁻¹),
    show (1/25:ℝ)*↑(25:ℕ)=1 by norm_num,show (15/725:ℝ)*↑(25:ℕ)=15/29 by norm_num,
    rpow_one,inv_rpow hp.le,← rpow_neg hp.le] at he
  rw [mul_left_comm,mul_comm _ s.rate]
  apply le_trans (mul_le_mul_of_nonneg_left he hp.le)
  conv_lhs => lhs; rw [← Real.rpow_one (b:ℝ)]
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hb' (by norm_num)

variable {s : Plan}
theorem hi_tariff {b : ℕ} (h : s.hi_valid) (hp : 0 < s.lower)
    (hl : s.lower ≤ b) (hu : b ≤ s.upper) :
    (1+s.coeff*(b:ℝ)⁻¹)^25 * ∑ j ∈ range b, (1 / factor s.n s.u (root b j))^25 ≤
      (b:ℝ)^(14/29:ℝ) := by
  have hb := hp.trans_le hl
  have hc := s.coeff_nn
  exact (mul_le_mul_of_nonneg_left (Precise.factor_sum hb hl h.2.1)
    (by positivity)).trans (hi_expense s hb (hi_at_base s h.2.2 hp hl hu))

end
end DigitCover.Abacus.Plan
namespace DigitCover.Abacus.Precise
noncomputable section
open Finset Strip
open Plan
theorem hi_end_check (s : Plan) (b : ℕ) (hb : 0 < b)
    (hc : s.avg^29 * (1000*b+s.cap)^725 * b^15 ≤ 1000000^29 * (1000*b)^725) :
    s.hi_endpoint (b:ℝ)⁻¹ := by
  have hp : 0 < (b:ℝ) := by positivity
  apply hi_endpoint_of _ (by positivity)
  rw [rate,coeff,show 1+s.cap/(1000:ℝ)*(b:ℝ)⁻¹ = (1000*b+s.cap:ℝ)/(1000*b) by
    field_simp,div_pow,div_pow,div_mul_div_comm,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hc


theorem full_ok : full.hi_valid := by
  refine ⟨full_check,full_cert,?_,?_⟩ <;>
    apply hi_end_check <;> decide +kernel

theorem short_ok : short.hi_valid := by
  refine ⟨short_check,short_cert,?_,?_⟩ <;>
    apply hi_end_check <;> decide +kernel

variable {p : Site} {b : ℕ}
theorem choose_hi (hp : Regular p b 2) (hl : 259 ≤ b) (hu : b ≤ 333)
    (he : p.m = b-2 ∨ p.m = b) : ∃ s : Plan, s.hi_valid ∧ Suitable s b 2 p.m := by
  have ht := hp.top
  rcases he with h₂|h₂
  · refine ⟨short,short_ok,choose_plan (g:=2) (a:=259/257) (v:=259/128) (by norm_num)
      (by norm_num) short_ok.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
    · change 259 ≤ b; omega
    · change b ≤ 333; omega
    · intro r hr; change 128 ≤ len 2 r p.m; rw [mem_range] at hr; unfold len; omega
    · change p.m + 2 * 1 ≤ b; omega
    · have hx : 257*(b:ℝ) ≤ 259*p.m := by exact_mod_cast (show 257*b ≤ 259*p.m by omega)
      linarith only [hx]
    · intro r hr
      have hx : 128*(b:ℝ) ≤ 259*len 2 r p.m := by
        exact_mod_cast (show 128*b ≤ 259*len 2 r p.m by rw [mem_range] at hr; unfold len; omega)
      linarith only [hx]
    · norm_num [Plan.coeff,Plan.fee,short]
  · refine ⟨full,full_ok,choose_plan (g:=0) (a:=259/259) (v:=259/129) (by norm_num)
      (by norm_num) full_ok.1 (by decide) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_⟩
    · change 259 ≤ b; omega
    · change b ≤ 333; omega
    · intro r hr; change 129 ≤ len 2 r p.m; rw [mem_range] at hr; unfold len; omega
    · change p.m + 2 * 0 ≤ b; omega
    · have hx : 259*(b:ℝ) ≤ 259*p.m := by exact_mod_cast (show 259*b ≤ 259*p.m by omega)
      linarith only [hx]
    · intro r hr
      have hx : 129*(b:ℝ) ≤ 259*len 2 r p.m := by
        exact_mod_cast (show 129*b ≤ 259*len 2 r p.m by rw [mem_range] at hr; unfold len; omega)
      linarith only [hx]
    · norm_num [Plan.coeff,Plan.fee,full]

theorem bank_price {s : Plan} (hv : s.hi_valid) (hp : Regular p b 2) (hc : b.Coprime 2) (hs : Suitable s b 2 p.m) :
    (b:ℝ)^25 * testPrice b 25 (bank s p 2) ≤
      ((p.left.card:ℝ)*p.right.card)^25 * (b:ℝ)^(14/29:ℝ) := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  simp only [Site.left,Site.right,ite_eq_right hp.free,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [testPrice,mul_sum]
  apply le_trans (b:=∑ i ∈ range b, ((p.m:ℝ)*p.m)^25 * (feeAt s b (ix b 2 i))^25)
  · apply sum_le_sum
    intro i _
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (row_bound hp hs i) _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_image (f:=fun j => (feeAt s b j)^25) (inj hc)]
  apply le_trans (b:=∑ j ∈ range b, (feeAt s b j)^25)
  · apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (ix_lt hb 2 i))
    intro j _ _
    have hh := s.coeff_nn
    have ht := factor_pos (show ‖root b j‖ = 1 from e_norm' _) s.n s.u
    unfold feeAt
    positivity
  simp only [feeAt,mul_pow,← mul_sum]
  exact Plan.hi_tariff hv hs.pos hs.lower hs.upper


end
end DigitCover.Abacus.Precise

namespace DigitCover.Fine
noncomputable section
open Finset Real
variable {β : Type} {h b d q : ℕ} {c : Fin h → Channel β} {p : Board h}

def tariff (b q : ℕ) (c : Channel β) (p : Site) :=
  (b:ℝ)^q * expense c p ≤ ((p.left.card:ℝ) * p.right.card)^q *
    ((b:ℝ)^(14/29:ℝ) * (if p.pin then (b:ℝ)^(q+1) else 1))

theorem all_tariffs (hc : ∀ j, (c j).Admissible (p j) b d q)
    (ht : ∀ j, tariff b q (c j) (p j)) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U) :
    ((b:ℝ)^h)^q * (∏ j, expense (c j) (p j)) ≤
      ((box p).card:ℝ)^q * ((b:ℝ)^(14/29:ℝ))^h * ((b:ℝ)^(q+1))^U.card := by
  have he := prod_le_prod₀ (s := univ) (fun j _ =>
    mul_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^q) (expense_nonneg (hc j))) (fun j _ => ht j)
  have hr : (∏ j, if (p j).pin then (b:ℝ)^(q+1) else 1) = ((b:ℝ)^(q+1))^U.card := by
    have e : univ.filter (fun j => (p j).pin = true) = U := by ext; simp [hf]
    rw [prod_ite, e, prod_const, prod_const_one,mul_one]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_mul_distrib,hr,
    prod_const,card_univ,Fintype.card_fin,prod_pow,prod_mul_distrib] at he
  rw [box,card_product,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_prod,pow_right_comm (b:ℝ) h q, mul_assoc]
  exact he

theorem gain_tariff {k u : ℕ} (hb : 100 ≤ b) (hu : u ≤ h/20000) (hk : k ≤ 24) :
    let X := ((b^h:ℕ):ℝ)
    (X^(1/50000:ℝ))^k * (X^(-(243/1000:ℝ)))^2 *
      ((X^(1/50000:ℝ))^2)^(k+1) * ((b:ℝ)^(14/29:ℝ))^h * ((b:ℝ)^(k+1+1))^u ≤
      (exp (-(1/20000:ℝ)*h))^(k+1) := by
  intro X
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast (show 64 ≤ b by omega)
  have hpos : 0 < (b:ℝ) := by linarith
  have hl : 4 ≤ log b := by
    have e := log_le_log (by norm_num : (0:ℝ)<64) hb'
    rw [show (64:ℝ)=2^6 by norm_num, log_pow] at e
    push_cast at e
    linarith only [e,log_two_gt_d9]
  have hu' : (u:ℝ) * 20000 ≤ h := by exact_mod_cast (show u*20000 ≤ h by omega)
  have hk' : (k:ℝ) ≤ 24 := by exact_mod_cast hk
  have hv : (k:ℝ)*h ≤ 24*h := mul_le_mul_of_nonneg_right hk' (by positivity)
  have hw : (k:ℝ)*u ≤ 24*u := mul_le_mul_of_nonneg_right hk' (by positivity)
  unfold X
  rw [Nat.cast_pow,← rpow_natCast_mul hpos.le,← rpow_natCast_mul hpos.le,
    ← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,
    ← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le, ← pow_mul,
    ← rpow_natCast (b:ℝ) ((k+1+1)*u),← rpow_add hpos,← rpow_add hpos,
    ← rpow_add hpos,← rpow_add hpos, rpow_def_of_pos hpos,← exp_nat_mul,exp_le_exp]
  push_cast
  have hv' := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ log b)
  have hw' := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ log b)
  have hu'' := mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ log b)
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h)
  linarith only [hv',hw',hu'',hl',hv,Nat.cast_nonneg (α:=ℝ) h]
theorem channel_bound {k : ℕ} {B : ℝ} (hB : 0 < B) (hb : 100 ≤ b) (hk : k ≤ 24)
    (hp : ∀ j, (p j).Good b) (hc : ∀ j, (c j).Admissible (p j) b d (k+1))
    (ht : ∀ j, tariff b (k+1) (c j) (p j)) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U) (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ)) :
    output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  have hh := combine_prices hB (Nat.cast_nonneg (α:=ℝ) (box p).card) (exp_pos _).le
    (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (b^h)) (1/50000:ℝ))
    (energy_pow (by omega : 0 < b) hp hc (by positivity) hm h₂ hg)
    (all_tariffs hc ht U hf) (gain_tariff hb hu hk)
  rcases (Nat.cast_nonneg (α:=ℝ) (box p).card).eq_or_lt with he|he
  · rw [output,← he,inv_zero,zero_mul]
    positivity
  rw [output,inv_mul_le_iff₀ he]
  exact (pow_le_pow_iff_left₀ (energy_nonneg ..) (by positivity) (Nat.succ_ne_zero k)).mp hh

variable {p : Site} {s : Stage ℕ β}
theorem pin_tariff (u : β) (hb : 100 ≤ b) (hp : p.pin = true) (q : ℕ) :
    tariff b q (pinChannel u b) p := by
  simp only [tariff,expense,Site.left,Site.right,hp,ite_true,pinChannel,sum_singleton,
    card_singleton,Nat.cast_one,one_mul,one_pow,← pow_succ]
  exact le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num))

open DigitCover.Frame
theorem admissible (hb : 0 < b) (hq : 0 < q) (hp : p.Good b) (hn : p.pin ≠ true)
    (hr : s.inputs = p.right) (hu : s.charge = fun y : ℕ => (y:ℤ))
    (hs : full s) (hg : positiveGram s)
    (hc : ∀ j ∈ range b, controls s p d (group p b d j))
    (ht : (b:ℝ)^q * testPrice b q s ≤ ((p.left.card:ℝ)*p.right.card)^q *
      (b:ℝ)^(14/29:ℝ)) :
    ∃ c : Channel β, c.Admissible p b d q ∧ tariff b q c p := by
  obtain ⟨B,he⟩ := make_exact s hs p d
  have hh : (build s B).pointStage p = s := by
    simp only [Channel.pointStage,build,← hr,← hu]
  have hpg : positiveGram ((build s B).pointStage p) := hh.symm ▸ hg
  refine ⟨sampled (build s B) p b q, sampled_ready hb hq _ hpg ?_
    (key_sound hb hp hn hr he hc), ?_⟩
  · intro z _ y hy
    exact recover he z y (by rwa [hr])
  have hx : expense (sampled (build s B) p b q) p =
      testPrice b q ((build s B).pointStage p) := allocation_total hb hq _ hpg
  rw [tariff,hx,ite_eq_right hn,mul_one,hh]
  exact ht

end
end DigitCover.Fine
namespace DigitCover.Abacus.Precise
noncomputable section
open Strip
variable {b : ℕ} {p : Site}

theorem get (hp : Regular p b 2) (hc : b.Coprime 2) (hl : 259 ≤ b) (hu : b ≤ 333)
    (he : p.m = b-2 ∨ p.m = b) :
    ∃ c : Channel Slot, c.Admissible p b 2 25 ∧ Fine.tariff b 25 c p := by
  obtain ⟨s,hv,hs⟩ := choose_hi hp hl hu he
  exact Fine.admissible (hs.pos.trans_le hs.lower) (by decide) hp.good hp.free rfl rfl
    (bank_full hp hs) (bank_gram hp hs) (fun j _ => bank_control hp hs j) (bank_price hv hp hc hs)

end
end DigitCover.Abacus.Precise

namespace DigitCover.Rim
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l : ℕ}

abbrev Kernel := ℕ → ℕ → ℝ
def act (l : ℕ) (M : Kernel) (f : ℕ → ℂ) (i : ℕ) := ∑ j ∈ range l, (M i j:ℂ)*f j
def dot (l : ℕ) (f g : ℕ → ℂ) := ∑ j ∈ range l, br (f j) (g j)
def form (l : ℕ) (M : Kernel) (f : ℕ → ℂ) := dot l (act l M f) f
def sym (M : Kernel) := ∀ i j, M i j = M j i

theorem br_sum {α : Type} (S : Finset α) (f : α → ℂ) (x : ℂ) :
    br (∑ i ∈ S, f i) x = ∑ i ∈ S, br (f i) x := by simp [br,sum_mul,Complex.re_sum]
theorem br_scale (r : ℝ) (x y : ℂ) : br (r*x) y = r*br x y := by
  rw [br,mul_assoc,Complex.re_ofReal_mul,br]
theorem br_plus (x y z : ℂ) : br (x+y) z = br x z + br y z := by
  simp only [br,add_mul,Complex.add_re]
theorem br_minus (x y z : ℂ) : br (x-y) z = br x z - br y z := by
  simp only [br,sub_mul,Complex.sub_re]
theorem dot_comm (l : ℕ) (f g : ℕ → ℂ) : dot l f g = dot l g f :=
  sum_congr rfl fun _ _ => br_sym _ _
theorem dot_self (l : ℕ) (f : ℕ → ℂ) : dot l f f = ∑ j ∈ range l, ‖f j‖^2 := by
  simp only [dot,br_sq]
theorem dot_act {M : Kernel} (hs : sym M) (l : ℕ) (f g : ℕ → ℂ) :
    dot l (act l M f) g = dot l (act l M g) f := by
  simp only [dot,act,br_sum,br_scale]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j,br_sym]
theorem form_eq (l : ℕ) (M : Kernel) (f : ℕ → ℂ) :
    form l M f = ∑ i ∈ range l, ∑ j ∈ range l, M i j * br (f j) (f i) := by
  simp only [form,dot,act,br_sum,br_scale]

structure Rows (l : ℕ) (M : Kernel) where
  count : ℕ
  col : ℕ → ℕ → ℂ
  eq : ∀ i ∈ range l, ∀ j ∈ range l,
    gram (range count) col (i,j) = (M i j:ℂ)

variable {M : Kernel}
theorem Rows.total (A : Rows l M) (f : ℕ → ℂ) :
    ∑ k ∈ range A.count, ‖∑ i ∈ range l, f i * A.col i k‖^2 = form l M f := by
  have he : ((∑ k ∈ range A.count, ‖∑ i ∈ range l, f i * A.col i k‖^2 : ℝ):ℂ) =
      ∑ i ∈ range l, ∑ j ∈ range l, (M i j:ℂ)*(f i * conj (f j)) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,map_mul,
      sum_mul,mul_sum]
    rw [sum_comm (s:=range A.count),sum_comm (s:=range l) (t:=range l)]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← A.eq j hj i hi,gram,sum_mul]
    exact sum_congr rfl fun k _ => by dsimp; ring
  rw [← Complex.ofReal_re (∑ k ∈ range A.count, ‖∑ i ∈ range l, f i * A.col i k‖^2),he,
    form_eq]
  simp only [Complex.re_sum,Complex.re_ofReal_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [br_sym,br]

theorem rows_exist (hs : sym M) (hn : ∀ f, 0 ≤ form l M f) :
    Nonempty (Rows l M) := by
  let W : Matrix (Fin l) (Fin l) ℝ := fun i j => M i j
  have hp : W.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.IsHermitian.ext fun i j => by simp [W,hs j.val i.val]
    intro f
    let g : ℕ → ℂ := fun i => if h : i < l then (f ⟨i,h⟩:ℂ) else 0
    apply (hn g).trans_eq
    rw [form_eq,← Fin.sum_univ_eq_sum_range,dotProduct]
    apply sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range,Matrix.mulVec,dotProduct,mul_sum]
    apply sum_congr rfl
    intro j _
    simp [W,g,i.isLt,j.isLt,br]
    ring
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  refine ⟨⟨m,fun i k => if h : i < l then
    if u : k < m then (v ⟨k,u⟩ ⟨i,h⟩:ℂ) else 0 else 0,?_⟩⟩
  intro i hi j hj
  rw [mem_range] at hi hj
  have he := congrArg (fun X : Matrix (Fin l) (Fin l) ℝ => X ⟨i,hi⟩ ⟨j,hj⟩) hv
  simp only [W,Matrix.sum_apply,Matrix.vecMulVec_apply,star_trivial] at he
  rw [gram,← Fin.sum_univ_eq_sum_range,he]
  simp [hi,hj]

end
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l i j : ℕ} {C : ℝ} {D : ℕ → ℝ} {M N : Kernel}

structure Safe (l : ℕ) (C : ℝ) (D : ℕ → ℝ) (M N : Kernel) : Prop where
  pos : 0 < C
  dp : ∀ i ∈ range l, 0 < D i
  sm : sym M
  sn : sym N
  bound : ∀ i j, |M i j| ≤ N i j
  degree : ∀ i ∈ range l, ∑ j ∈ range l, N i j = C-D i

theorem Safe.nn (h : Safe l C D M N) (i j : ℕ) : 0 ≤ N i j :=
  (abs_nonneg _).trans (h.bound i j)
theorem Safe.right (h : Safe l C D M N) : Safe l C D N N :=
  ⟨h.pos,h.dp,h.sn,h.sn,fun i j => (abs_of_nonneg (h.nn i j)).le,h.degree⟩

theorem br_le (x y : ℂ) : |br x y| ≤ (‖x‖^2+‖y‖^2)/2 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  linarith only [sq_nonneg (‖x‖-‖y‖)]

theorem Safe.adj_bound (h : Safe l C D M N) (f : ℕ → ℂ) :
    |form l M f| ≤ C * dot l f f - ∑ i ∈ range l, D i * ‖f i‖^2 := by
  have he : ∑ i ∈ range l, ∑ j ∈ range l, N i j * ‖f i‖^2 =
      C * dot l f f - ∑ i ∈ range l, D i * ‖f i‖^2 := by
    rw [dot_self,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [← sum_mul,h.degree i hi,sub_mul]
  have he' : ∑ i ∈ range l, ∑ j ∈ range l, N i j * ‖f j‖^2 =
      C * dot l f f - ∑ i ∈ range l, D i * ‖f i‖^2 := by
    rw [sum_comm,← he]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.sn]
  rw [form_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i ∈ range l, ∑ j ∈ range l, N i j * ((‖f j‖^2+‖f i‖^2)/2))
  · apply sum_le_sum
    intro i _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul (h.bound i j) (br_le _ _) (abs_nonneg _) (h.nn i j)
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,he,he']
  linarith

def cover (l : ℕ) (C : ℝ) (D : ℕ → ℝ) (M : Kernel) : Kernel :=
  fun i j => ((if i = j then C else 0) + M i j +
    ∑ k ∈ range l, (M k i * M k j)/D k) / C^2

theorem Safe.cover_sym (h : Safe l C D M N) : sym (cover l C D M) := by
  intro i j
  unfold cover
  simp only [h.sm i j,show (i=j) = (j=i) by exact propext eq_comm]
  simp only [mul_comm (M _ i)]

theorem Safe.cover_abs (h : Safe l C D M N) (i j : ℕ) :
    |cover l C D M i j| ≤ cover l C D N i j := by
  rw [cover,cover,abs_div,abs_of_nonneg (sq_nonneg C)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add _ (h.bound i j)
    split <;> simp [abs_of_pos h.pos]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  rw [abs_div,abs_mul,abs_of_pos (h.dp k hk)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (h.bound k i) (h.bound k j) (abs_nonneg _) (h.nn ..)) (h.dp k hk).le

theorem Safe.cover_nn (h : Safe l C D M N) (i j : ℕ) :
    0 ≤ cover l C D N i j := (abs_nonneg _).trans (h.cover_abs i j)

theorem br_sum' {α : Type} (S : Finset α) (f : α → ℂ) (x : ℂ) :
    br x (∑ i ∈ S, f i) = ∑ i ∈ S, br x (f i) := by simp [br,mul_sum,Complex.re_sum]
theorem br_scale' (r : ℝ) (x y : ℂ) : br x (r*y) = r*br x y := by
  rw [br_sym,br_scale,br_sym]
theorem square_sum (l : ℕ) (D : ℕ → ℝ) (M : Kernel) (f : ℕ → ℂ) :
    (∑ i ∈ range l, ∑ j ∈ range l, (∑ k ∈ range l, M k i * M k j / D k)*br (f j) (f i)) =
      ∑ k ∈ range l, ‖act l M f k‖^2/D k := by
  simp only [sum_mul,div_mul_eq_mul_div,← br_sq,act,br_sum',br_sum,br_scale,br_scale',mul_sum,
    sum_div]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by ring

theorem cover_eq (l : ℕ) (C : ℝ) (D : ℕ → ℝ) (M : Kernel) (f : ℕ → ℂ) :
    form l (cover l C D M) f = (C*dot l f f + form l M f +
      ∑ k ∈ range l, ‖act l M f k‖^2/D k) / C^2 := by
  rw [form_eq,form_eq,dot_self,← square_sum]
  simp only [cover,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  have he : ∑ i ∈ range l, ∑ j ∈ range l, (if i=j then C else 0)*br (f j) (f i) =
      C * ∑ i ∈ range l, ‖f i‖^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left hi,br_sq]
  rw [he]

theorem Safe.cover_low (h : Safe l C D M N) (f : ℕ → ℂ) :
    (∑ i ∈ range l, D i * ‖f i‖^2) / C^2 ≤ form l (cover l C D M) f := by
  rw [cover_eq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn := sum_nonneg (s:=range l) fun i hi =>
    div_nonneg (sq_nonneg ‖act l M f i‖) (h.dp i hi).le
  linarith only [hn,neg_le_abs (form l M f),h.adj_bound f]

theorem Safe.cover_positive (h : Safe l C D M N) (f : ℕ → ℂ) :
    0 ≤ form l (cover l C D M) f :=
  le_trans (div_nonneg (sum_nonneg fun i hi => mul_nonneg (h.dp i hi).le (sq_nonneg _))
    (sq_nonneg _)) (h.cover_low f)

def Safe.rows (h : Safe l C D M N) : Rows l (cover l C D M) :=
  Classical.choice (rows_exist h.cover_sym h.cover_positive)

theorem Safe.ranked (h : Safe l C D M N) (f : ℕ → ℂ)
    (hf : ∀ k ∈ range h.rows.count, (∑ i ∈ range l, f i * h.rows.col i k) = 0)
    (i : ℕ) (hi : i ∈ range l) : f i = 0 := by
  have he := h.rows.total f
  rw [sum_eq_zero (fun k hk => by rw [hf k hk]; simp)] at he
  have hz := (div_le_iff₀ (pow_pos h.pos 2)).mp
    ((h.cover_low f).trans_eq he.symm)
  rw [zero_mul] at hz
  have hn (j : ℕ) (hj : j ∈ range l) := mul_nonneg (h.dp j hj).le (sq_nonneg ‖f j‖)
  have hv := (sum_eq_zero_iff_of_nonneg hn).mp (hz.antisymm (sum_nonneg hn)) i hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left (h.dp i hi).ne'))

end
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset Abacus
variable {l k g j : ℕ}

def chk (P : Prop) [Decidable P] : ℝ := if P then 1 else 0
def hop (k : ℕ) : Kernel := fun x y => chk (x+k=y) + chk (y+k=x)
def tail (l k x : ℕ) := chk (x < k) + chk (l-1-x < k)
def arc (l k g : ℕ) (w : ℝ) : Kernel := fun x y =>
  hop k x y + w*hop (l+g-k) x y + 2*tail l k x*chk (x=y)

theorem chk_nn (P : Prop) [Decidable P] : 0 ≤ chk P := by unfold chk; split <;> norm_num
theorem hop_nn (k x y : ℕ) : 0 ≤ hop k x y := add_nonneg (chk_nn _) (chk_nn _)
theorem tail_nn (l k x : ℕ) : 0 ≤ tail l k x := add_nonneg (chk_nn _) (chk_nn _)

theorem arc_sym (l k g : ℕ) (w : ℝ) : sym (arc l k g w) := by
  intro x y
  by_cases e : x = y
  · rw [e]
  have hc : chk (x=y) = 0 := by simp [chk,e]
  have hc' : chk (y=x) = 0 := by simp [chk,Ne.symm e]
  rw [arc,arc,hc,hc']
  unfold hop
  ring

theorem arc_abs (l k g x y : ℕ) :
    |arc l k g (-1) x y| ≤ arc l k g 1 x y := by
  simp only [arc,one_mul,neg_one_mul,abs_le]
  have he := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (tail_nn l k x))
    (chk_nn (x=y))
  constructor <;> linarith only [he,hop_nn k x y,hop_nn (l+g-k) x y]

theorem hop_sum (l k x : ℕ) :
    ∑ y ∈ range l, hop k x y = chk (x+k<l) + chk (k≤x ∧ x-k<l) := by
  simp only [hop,chk,sum_add_distrib,sum_ite_eq,mem_range]
  by_cases h : k ≤ x
  · simp [show ∀ y : ℕ, y+k=x ↔ y=x-k by intro; omega,h]
  simp [show ∀ y : ℕ, y+k≠x by intro; omega,h]

theorem arc_sum (hj : j < l) (hk : k ≤ l) (g : ℕ) :
    ∑ y ∈ range l, arc l k g 1 j y =
      2 + (chk (j < k)+chk (j+g < k)) +
        (chk (l-1-j < k)+chk (l-1-j+g < k)) := by
  simp only [arc,one_mul,sum_add_distrib,← mul_sum,hop_sum]
  rw [show ∑ y ∈ range l, chk (j=y) = 1 by simp [chk,hj],mul_one]
  have h₁ : chk (j+k<l) + chk (l-1-j<k) = 1 := by unfold chk; split_ifs <;> first | omega | norm_num
  have h₂ : chk (k≤j ∧ j-k<l) + chk (j<k) = 1 := by unfold chk; split_ifs <;> first | omega | norm_num
  have h₃ : chk (j+(l+g-k)<l) = chk (j+g<k) := by unfold chk; split_ifs <;> first | omega | rfl
  have h₄ : chk (l+g-k≤j ∧ j-(l+g-k)<l) = chk (l-1-j+g<k) := by
    unfold chk; split_ifs <;> first | omega | rfl
  unfold tail
  linarith only [h₁,h₂,h₃,h₄]

end

structure Spec where
  n : ℕ
  gap : ℕ
  u : ℕ → ℕ

namespace Spec
open Finset Abacus
def base (s : Spec) := 1000 + 2 * codeSum s.u s.n
def drift (s : Spec) (j : ℕ) := codeSum (fun i =>
  (if j < i+1 then s.u i else 0)+(if j+s.gap < i+1 then s.u i else 0)) s.n

noncomputable section
variable {s : Spec} {l i j : ℕ}

def Fit (s : Spec) (l : ℕ) := codeSum s.u s.n ≤ 249 ∧ 2*s.n ≤ l
def C (s : Spec) := (s.base:ℝ)/1000
def D (s : Spec) (l i : ℕ) := 1 - (s.drift i + (s.drift (l-1-i):ℝ))/1000
def v (s : Spec) (i : ℕ) := (s.u i:ℝ)/1000
def edges (s : Spec) (l : ℕ) (w : ℝ) : Kernel := fun x y =>
  ∑ i ∈ range s.n, s.v i * arc l (i+1) s.gap w x y

theorem C_eq (s : Spec) : s.C = 1 + 2 * ∑ i ∈ range s.n, s.v i := by
  simp only [C,base,v,cs_def,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sum,← sum_div]
  ring
theorem C_pos (s : Spec) : 0 < s.C := by unfold C base; positivity
theorem v_nn (s : Spec) (i : ℕ) : 0 ≤ s.v i := by unfold v; positivity
theorem drift_le (h : s.Fit l) (j : ℕ) : s.drift j ≤ 498 := by
  apply le_trans (b:=2*codeSum s.u s.n) _ (by have := h.1; omega)
  rw [drift,cs_def,cs_def,mul_sum]
  apply sum_le_sum
  intro i _
  split_ifs <;> omega
theorem drift_zero (h : s.n ≤ j) : s.drift j = 0 := by
  rw [drift,cs_def]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  split_ifs <;> omega
theorem D_pos (h : s.Fit l) (j : ℕ) : 0 < s.D l j := by
  rw [D]
  have hh (i : ℕ) : (s.drift i:ℝ) ≤ 498 := by exact_mod_cast drift_le h i
  linarith only [hh j,hh (l-1-j)]

theorem drift_eq (s : Spec) (j : ℕ) :
    ∑ i ∈ range s.n, s.v i * (chk (j < i+1) + chk (j+s.gap < i+1)) =
      (s.drift j:ℝ)/1000 := by
  rw [drift,cs_def,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [chk,v]
  split_ifs <;> push_cast <;> ring

theorem edges_sym (s : Spec) (l : ℕ) (w : ℝ) : sym (s.edges l w) := by
  intro i j
  exact sum_congr rfl fun k _ => by rw [arc_sym l (k+1) s.gap w i j]
theorem ready (h : s.Fit l) :
    Safe l s.C (s.D l) (s.edges l (-1)) (s.edges l 1) := by
  refine ⟨s.C_pos,fun i _ => D_pos h i,s.edges_sym _ _,s.edges_sym _ _,?_,?_⟩
  · intro i j
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul,abs_of_nonneg (s.v_nn k)]
    exact mul_le_mul_of_nonneg_left (arc_abs ..) (s.v_nn k)
  intro j hj
  unfold edges
  rw [sum_comm]
  have hh (i : ℕ) (hi : i ∈ range s.n) :
      ∑ y ∈ range l, s.v i * arc l (i+1) s.gap 1 j y =
        s.v i * (2 + (chk (j < i+1) + chk (j+s.gap < i+1)) +
          (chk (l-1-j < i+1) + chk (l-1-j+s.gap < i+1))) := by
    rw [← mul_sum,arc_sum (mem_range.mp hj) (by have := h.2; rw [mem_range] at hi; omega)]
  rw [sum_congr rfl hh,C_eq,D]
  simp only [mul_add (s.v _) (2+_) _,mul_add (s.v _) 2 _,sum_add_distrib,
    drift_eq,← sum_mul]
  ring

end
end Spec
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l : ℕ} {C : ℝ} {D : ℕ → ℝ} {M N : Kernel}

def delta (C : ℝ) (q f : ℕ → ℂ) := fun i => C*q i - f i

theorem dot_delta (l : ℕ) (C : ℝ) (q f g : ℕ → ℂ) :
    dot l (delta C q f) g = C * dot l q g - dot l f g := by
  simp only [delta,dot,br_minus,br_scale,sum_sub_distrib,← mul_sum]

theorem dot_delta' (l : ℕ) (C : ℝ) (q f g : ℕ → ℂ) :
    dot l g (delta C q f) = C * dot l g q - dot l g f := by
  rw [dot_comm,dot_delta,dot_comm l q,dot_comm l f]

theorem delta_eq (l : ℕ) (C : ℝ) (q f : ℕ → ℂ) :
    dot l (delta C q f) (delta C q f) =
    C^2 * dot l q q - 2*C * dot l f q + dot l f f := by
  rw [dot_delta,dot_delta',dot_delta',dot_comm l q f]
  ring

theorem delta_form (hs : sym M) (l : ℕ) (C : ℝ) (q f : ℕ → ℂ) :
    form l M (delta C q f) =
    C^2 * form l M q - 2*C * dot l (act l M f) q + form l M f := by
  unfold form
  rw [dot_delta',dot_act hs l _ q,dot_act hs l _ f,dot_delta',dot_delta',dot_act hs l q f]
  ring

theorem young {d : ℝ} (hd : 0 < d) (x y : ℂ) :
    2*br x y ≤ d*‖y‖^2 + ‖x‖^2/d := by
  have he : br x y ≤ ‖x‖*‖y‖ := by
    simpa only [br,norm_mul,RCLike.norm_conj] using Complex.re_le_norm (x*conj y)
  rw [← sub_le_iff_le_add',le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right he hd.le,sq_nonneg (d*‖y‖-‖x‖)]

theorem Safe.major (h : Safe l C D M N) (q f : ℕ → ℂ) :
    2*dot l f q - (C*dot l q q - form l M q) ≤ form l (cover l C D M) f := by
  let u := delta C q f
  have he := (le_abs_self _).trans (h.adj_bound u)
  have hh : 2 * dot l (act l M f) u ≤
      (∑ i ∈ range l, D i * ‖u i‖^2) + ∑ i ∈ range l, ‖act l M f i‖^2 /D i := by
    rw [dot,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i hi => young (h.dp i hi) _ _
  rw [cover_eq,le_div_iff₀ (pow_pos h.pos 2)]
  unfold u at he hh
  rw [delta_eq,delta_form h.sm] at he
  rw [dot_delta'] at hh
  change 2*(C * dot l (act l M f) q - form l M f) ≤ _ at hh
  linarith only [he,hh]

end
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset Abacus.Plan
open scoped ComplexConjugate
variable {l t u k g : ℕ}

theorem corr_sum (l k : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range l, ∑ j ∈ range l, chk (i+k=j)*br (f j) (f i) = corr l k f := by
  simp only [chk,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range]
  rw [← sum_filter,show (range l).filter (fun i => i+k < l) = range (l-k) by
    ext i; simp; omega,corr]
  exact sum_congr rfl fun _ _ => br_sym _ _

theorem hop_form (l k : ℕ) (f : ℕ → ℂ) : form l (hop k) f = 2 * corr l k f := by
  simp only [form_eq,hop,add_mul,sum_add_distrib,corr_sum]
  rw [two_mul]
  congr 1
  rw [sum_comm,← corr_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [br_sym]

theorem arc_form (l k g : ℕ) (f : ℕ → ℂ) :
    form l (arc l k g (-1)) f =
    2*(corr l k f - corr l (l+g-k) f +
      (∑ i ∈ range l, if i < k then ‖f i‖^2 else 0) +
      ∑ i ∈ range l, if l-1-i < k then ‖f i‖^2 else 0) := by
  have he (i : ℕ) (hi : i ∈ range l) :
      ∑ j ∈ range l, 2*tail l k i*chk (i=j)*br (f j) (f i) =
      2*((if i < k then ‖f i‖^2 else 0)+(if l-1-i < k then ‖f i‖^2 else 0)) := by
    rw [show ∑ j ∈ range l, 2*tail l k i*chk (i=j)*br (f j) (f i) = 2*tail l k i*‖f i‖^2 by
      simp [chk,mul_ite,ite_mul,hi,br_sq]]
    simp only [tail,chk,add_mul,mul_assoc,mul_add,ite_mul,zero_mul,one_mul]
  have h₁ := hop_form l k f
  have h₂ := hop_form l (l+g-k) f
  rw [form_eq] at h₁ h₂
  simp only [form_eq,arc,add_mul,sum_add_distrib,one_mul,neg_mul,sum_neg_distrib,h₁,h₂]
  rw [sum_congr rfl he,← mul_sum,sum_add_distrib]
  ring

theorem edges_form (s : Spec) (l : ℕ) (w : ℝ) (f : ℕ → ℂ) :
    form l (s.edges l w) f =
    ∑ i ∈ range s.n, s.v i * form l (arc l (i+1) s.gap w) f := by
  simp only [form_eq,Spec.edges,sum_mul,mul_sum,mul_assoc]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]

namespace Spec
variable {s : Spec}

theorem contact (h : s.Fit l) (ht : t ≤ u) (hu : u ≤ l)
    (hg : t = 0 ∨ l ≤ u ∨ t+s.gap = u) (a b : ℂ) :
    let q := signal t u a b
    s.C*dot l q q - form l (s.edges l (-1)) q ≤ dot l q q := by
  intro q
  have he : ∑ i ∈ range s.n, s.v i * (2*dot l q q) ≤ form l (s.edges l (-1)) q := by
    rw [edges_form]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (s.v_nn i)
    rw [arc_form,dot_self]
    exact mul_le_mul_of_nonneg_left
      (echo ht hu hg (by rw [mem_range] at hi; have := h.2; omega : i+1 ≤ l) a b)
      (by norm_num)
  rw [← sum_mul] at he
  rw [C_eq]
  linarith only [he]

theorem cut (h : s.Fit l) (ht : t ≤ u) (hu : u ≤ l)
    (hg : t = 0 ∨ l ≤ u ∨ t+s.gap = u) (f : ℕ → ℂ) :
    Path.cut l t u f ≤ form l (cover l s.C (s.D l) (s.edges l (-1))) f := by
  let q := signal t u (mean (range t) f) (mean (Ico u l) f)
  have hp : dot l q q = Path.cut l t u f := by
    rw [dot_self]
    unfold q
    rw [two_parts ht hu _ _ (fun _ z => ‖z‖^2) (by simp),sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,(mean_pair _ _).2,(mean_pair _ _).2,Path.cut]
  have hf : dot l f q = Path.cut l t u f := by
    unfold dot q br
    rw [← Complex.re_sum,two_parts ht hu _ _ (fun j z => f j * conj z) (by simp),Complex.add_re,
      (mean_pair _ _).1,(mean_pair _ _).1,Path.cut]
  have he : s.C*dot l q q - form l (s.edges l (-1)) q ≤ dot l q q := contact h ht hu hg _ _
  exact le_trans (by rw [hf]; linarith only [hp,he]) ((ready h).major q f)

end Spec
end
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset Abacus
open scoped ComplexConjugate
variable {l k g j r b : ℕ} {z : ℂ} {f : ℕ → ℂ}

def tw (k r : ℕ) := 2*k+2*r-1
def flow (g r j k : ℕ) (z : ℂ) :=
  z^(2*k) + (if j < k then 2 else conj z^(2*k)) +
    (if j+g < k then conj z^(tw k r) else 0)
def voice (l j : ℕ) (x : ℂ) := if j ≤ l-1-j then x else conj x
def depth (l j : ℕ) := min j (l-1-j)

theorem hop_act (h : Path.Geometric f (z^2)) (hj : j < l) (k : ℕ) :
    act l (hop k) f j =
      f j * ((if j+k < l then z^(2*k) else 0) + (if k ≤ j then conj z^(2*k) else 0)) := by
  simp only [act,hop,chk,Complex.ofReal_add,add_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq,mem_range,Plan.advance h,pow_mul]
  by_cases hk : k ≤ j
  · simp only [show ∀ y : ℕ, y+k=j ↔ y=j-k by intro; omega,sum_ite_eq',mem_range,
      ite_eq_left (by omega : j-k < l),Plan.reverse h hk,map_pow,ite_eq_left hk,mul_add]
    split <;> simp
  simp only [show ∀ y : ℕ, y+k≠j by intro; omega,ite_false,sum_const_zero,ite_eq_right hk]
  split <;> simp

theorem twist (hk : 0 < k) (hl : k ≤ l) (hh : 2*(l+g)+2*r = b+1)
    (hz : ‖z‖ = 1) (hb : z^b = 1) :
    z^(2*(l+g-k)) = conj z^(tw k r) := by
  have he : 2*(l+g-k)+tw k r = b := by unfold tw; omega
  have h₁ : z * conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  conv_rhs => rw [← one_mul (conj z ^ _),← hb,← he,pow_add,mul_assoc,← mul_pow,h₁,one_pow,mul_one]

theorem arc_act (h : Path.Geometric f (z^2)) (hj : j < l) (hk : 0 < k) (hl : 2*k ≤ l)
    (hh : 2*(l+g)+2*r = b+1) (hz : ‖z‖ = 1) (hb : z^b = 1) :
    act l (arc l k g 1) f j = f j * voice l j (flow g r (depth l j) k z) := by
  have he : act l (arc l k g 1) f j =
      act l (hop k) f j + act l (hop (l+g-k)) f j + 2*(tail l k j:ℂ)*f j := by
    simp only [act,arc,one_mul,Complex.ofReal_add,add_mul,sum_add_distrib]
    simp [apply_ite Complex.ofReal,chk,mul_ite,ite_mul,hj]
  have ht := twist hk (by omega : k ≤ l) hh hz hb
  have hc := congrArg conj ht
  simp only [map_pow,starRingEnd_self_apply] at hc
  rw [he,hop_act h hj,hop_act h hj,ht,hc]
  by_cases hu : j ≤ l-1-j
  · simp only [voice,ite_eq_left hu,flow,depth,min_eq_left hu,tail,chk,
      ite_eq_left (by omega : j+k < l),ite_eq_right (by omega : ¬l+g-k ≤ j),
      ite_eq_right (by omega : ¬l-1-j < k),show j+(l+g-k)<l ↔ j+g<k by omega]
    by_cases hx : j < k
    · simp only [ite_eq_left hx,ite_eq_right (not_le.mpr hx),Complex.ofReal_add,Complex.ofReal_one,
        Complex.ofReal_zero]
      ring
    simp only [ite_eq_right hx,ite_eq_left (not_lt.mp hx),Complex.ofReal_add,Complex.ofReal_zero]
    ring
  simp only [voice,ite_eq_right hu,flow,depth,min_eq_right (le_of_not_ge hu),tail,chk,
    ite_eq_left (by omega : k ≤ j),ite_eq_right (by omega : ¬j+(l+g-k) < l),
    ite_eq_right (by omega : ¬j < k),show l+g-k ≤ j ↔ l-1-j+g<k by omega,
    map_add,apply_ite (starRingEnd ℂ),map_ofNat,map_pow,starRingEnd_self_apply,map_zero]
  by_cases hx : l-1-j < k
  · simp only [ite_eq_left hx,ite_eq_right (by omega : ¬ j+k < l),Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_zero]
    ring
  simp only [ite_eq_right hx,ite_eq_left (by omega : j+k < l),Complex.ofReal_add,Complex.ofReal_zero]
  ring

namespace Spec
variable {s : Spec}

def chord (s : Spec) (r j : ℕ) (z : ℂ) :=
  ∑ i ∈ range s.n, (s.v i:ℂ) * flow s.gap r j (i+1) z

theorem edges_act (hs : s.Fit l) (h : Path.Geometric f (z^2)) (hj : j < l)
    (hh : 2*(l+s.gap)+2*r = b+1) (hz : ‖z‖ = 1) (hb : z^b = 1) :
    act l (s.edges l 1) f j = f j * voice l j (s.chord r (depth l j) z) := by
  have he : act l (s.edges l 1) f j = ∑ i ∈ range s.n, (s.v i:ℂ) *
      act l (arc l (i+1) s.gap 1) f j := by
    simp only [act,edges,Complex.ofReal_sum,sum_mul,Complex.ofReal_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he,chord,voice]
  split
  · rename_i hw
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [arc_act h hj (Nat.succ_pos i) (by have := hs.2; rw [mem_range] at hi; omega) hh hz hb,
      voice,ite_eq_left hw,mul_left_comm]
  rename_i hw
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [arc_act h hj (Nat.succ_pos i) (by have := hs.2; rw [mem_range] at hi; omega) hh hz hb,
    voice,ite_eq_right hw,map_mul,Complex.conj_ofReal,mul_left_comm]

end Spec
end
end DigitCover.Rim

namespace DigitCover.Rim
open Finset Abacus
open scoped ComplexConjugate
variable {p p' n : ℕ} {u v : ℕ → ℕ} {F G : ℂ → ℂ}

def Packed (p : ℕ) (u : ℕ → ℕ) (F : ℂ → ℂ) :=
  ∀ T, Encoded T p (u 1) (u T) F

theorem Packed.plus (h : Packed p u F) (g : Packed p v G) :
    Packed p (fun t => u t+v t) (fun z => F z+G z) := fun t => (h t).add (g t)
theorem Packed.times (h : Packed p u F) (g : Packed p' v G) :
    Packed (p+p') (fun t => u t*v t) (fun z => F z*G z) := fun t => (h t).mul (g t)
theorem packed_const (p n : ℕ) : Packed p (fun t => n*t^p) (fun _ => n) :=
  fun t => by simp only [one_pow,mul_one]; exact constant t p n
theorem Packed.scale (h : Packed p u F) (n : ℕ) :
    Packed p (fun t => n*u t) (fun z => n*F z) := by
  simpa only [zero_add,pow_zero,mul_one] using (packed_const 0 n).times h
theorem Packed.replace (h : Packed p u F) (he : ∀ z, F z = G z) :
    Packed p u G := funext he ▸ h

theorem packed_sum {a : ℕ → ℕ → ℕ} {f : ℕ → ℂ → ℂ}
    (h : ∀ j ∈ range n, Packed p (a j) (f j)) :
    Packed p (fun t => codeSum (fun i => a i t) n) (fun z => ∑ i ∈ range n, f i z) := by
  induction n with
  | zero => simpa [codeSum] using packed_const p 0
  | succ n ih =>
    simp only [codeSum,sum_range_succ]
    exact (ih (fun i hi => h i (range_mono n.le_succ hi))).plus (h n (mem_range.mpr n.lt_succ_self))

def bead (c : Bool) (p k T : ℕ) := if c then T^(p-k) else T^(p+k)
noncomputable def side (c : Bool) (z : ℂ) := if c then conj z else z

theorem bead_ok (c : Bool) (k : ℕ) (hk : k ≤ p) :
    Packed p (bead c p k) (fun z => side c z^k) := by
  intro T
  refine ⟨Unit,univ,fun _ => 1,fun _ => if c then p-k else p+k,?_,?_,?_⟩
  · cases c <;> simp [bead]
  · cases c <;> simp [bead]
  intro z hz
  have he := Abacus.merge_bands hz hk
  rw [pow_add,mul_add] at he
  cases c <;> simp [side,pow_add,add_left_cancel he]

def flowNum (p g r j k : ℕ) (c : Bool) (T : ℕ) :=
  bead c p (2*k) T + (if j < k then 2*T^p else bead (!c) p (2*k) T) +
    (if j+g < k then bead (!c) p (tw k r) T else 0)

theorem flow_ok {r k : ℕ} (h : 2*k+1 ≤ p) (hr : r ≤ 1) (g j : ℕ) (c : Bool) :
    Packed p (flowNum p g r j k c) (fun z => side c (flow g r j k z)) := by
  have ha : Packed p (fun t => if j < k then 2*t^p else bead (!c) p (2*k) t)
      (fun z => if j < k then 2 else side (!c) z^(2*k)) := by
    by_cases h₁ : j < k
    · simpa [h₁] using packed_const p 2
    simpa only [ite_eq_right h₁] using bead_ok (!c) (2*k) (by omega : 2*k ≤ p)
  have hb : Packed p (fun t => if j+g < k then bead (!c) p (tw k r) t else 0)
      (fun z => if j+g < k then side (!c) z^(tw k r) else 0) := by
    by_cases h₁ : j+g < k
    · simpa only [ite_eq_left h₁] using bead_ok (!c) (tw k r) (by unfold tw; omega : tw k r ≤ p)
    simpa [h₁] using packed_const p 0
  apply (((bead_ok c (2*k) (by omega : 2*k ≤ p)).plus ha).plus hb).replace
  intro z
  cases c <;> simp [flow,side,map_ofNat,apply_ite (starRingEnd ℂ)]

end DigitCover.Rim

namespace DigitCover.Rim
open Finset Abacus
open scoped ComplexConjugate
variable {l n : ℕ}

theorem margin_sum {R : Type} [AddCommMonoid R] (h : 2*n ≤ l) (f : ℕ → R)
    (he : ∀ i, n ≤ i → f i = f n) :
    ∑ i ∈ range l, f (depth l i) = (l-2*n) • f n + 2 • ∑ j ∈ range n, f j := by
  have h₁ : ∑ i ∈ range n, f (depth l i) = ∑ i ∈ range n, f i :=
    sum_congr rfl fun i hi => by rw [depth,min_eq_left (by rw [mem_range] at hi; omega)]
  have h₂ : ∑ i ∈ Ico n (l-n), f (depth l i) = (l-2*n) • f n := by
    rw [← show (Ico n (l-n)).card = l-2*n by rw [Nat.card_Ico]; omega,← sum_const]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    exact he _ (by unfold depth; omega)
  have h₃ : ∑ i ∈ Ico (l-n) l, f (depth l i) = ∑ i ∈ range n, f i := by
    refine sum_bij' (fun i _ => l-1-i) (fun i _ => l-1-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_Ico.mp hi
      rw [mem_range]; omega
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Ico]; omega
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_Ico.mp hi
      omega
    · intro i hi
      rw [mem_range] at hi
      omega
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    rw [depth,min_eq_right (by omega)]
  rw [← sum_range_add_sum_Ico _ (show l-n ≤ l by omega),← sum_range_add_sum_Ico _ (show n ≤ l-n by omega),
    h₃,h₂,h₁,two_smul]
  ac_rfl

namespace Spec
def tab (s : Spec) (j : ℕ) := 1000-s.drift j
def rounding (s : Spec) (j : ℕ) := (100000000 + s.tab j - 1)/s.tab j

noncomputable section
variable {s : Spec} {l i j b r : ℕ} {f : ℕ → ℂ} {z : ℂ}

def coin (s : Spec) (r j : ℕ) (z : ℂ) :=
  (s.C + (s.chord r j z).re + ‖s.chord r j z‖^2 * (s.rounding j/100000:ℝ)) / s.C^2

def price (s : Spec) (r L : ℕ) (z : ℂ) :=
  (((L-2*s.n:ℕ):ℝ) * s.coin r s.n z + 2 * ∑ i ∈ range s.n, s.coin r i z) / L

theorem tab_eq (h : s.Fit l) (j : ℕ) :
    (s.tab j:ℝ) = 1000 - s.drift j := by
  rw [tab,Nat.cast_sub (by have := drift_le h j; omega),Nat.cast_ofNat]
theorem tab_pos (h : s.Fit l) (j : ℕ) : 0 < s.tab j := by
  unfold tab
  have := drift_le h j
  omega
theorem D_depth (h : s.Fit l) (hj : j < l) :
    s.D l j = s.tab (depth l j)/1000 := by
  have hn := h.2
  rw [D,tab_eq h,depth]
  cases le_total j (l-1-j) with
  | inl h₁ => rw [min_eq_left h₁,drift_zero (by omega : s.n ≤ l-1-j),Nat.cast_zero]; ring
  | inr h₁ => rw [min_eq_right h₁,drift_zero (by omega : s.n ≤ j),Nat.cast_zero]; ring

theorem rounding_le (h : s.Fit l) (j : ℕ) :
    (1000:ℝ)/s.tab j ≤ s.rounding j/100000 := by
  have hp := tab_pos h j
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hh := Nat.mod_add_div (100000000+s.tab j-1) (s.tab j)
  rw [Nat.mul_comm (s.tab j)] at hh
  have hm := Nat.mod_lt (100000000+s.tab j-1) hp
  unfold rounding
  exact_mod_cast (show 1000 * 100000 ≤ (100000000+s.tab j-1)/s.tab j * s.tab j by omega)

theorem coin_eq (s : Spec) (r : ℕ) (z : ℂ) (j : ℕ) (hj : s.n ≤ j) :
    s.coin r j z = s.coin r s.n z := by
  have he : s.chord r j z = s.chord r s.n z := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold flow
    simp only [ite_eq_right (by omega : ¬ j < i+1),ite_eq_right (by omega : ¬ j+s.gap < i+1),
      ite_eq_right (by omega : ¬ s.n < i+1),ite_eq_right (by omega : ¬ s.n+s.gap < i+1)]
  simp only [coin,he,rounding,tab,drift_zero hj,drift_zero (le_refl s.n)]

theorem coin_box (hs : s.Fit l) (h : Path.Geometric f (z^2)) (hj : j < l)
    (hh : 2*(l+s.gap)+2*r = b+1) (hz : ‖z‖ = 1) (hb : z^b = 1) :
    (s.C * ‖f j‖^2 + br (act l (s.edges l 1) f j) (f j) +
      ‖act l (s.edges l 1) f j‖^2 / s.D l j)/s.C^2 ≤
      s.coin r (depth l j) z := by
  let v := s.chord r (depth l j) z
  have hn : ‖voice l j v‖ = ‖v‖ := by unfold voice; split <;> simp
  have ht : br (f j * voice l j v) (f j) = v.re := by
    rw [br,mul_right_comm,Complex.mul_conj',h.mag]
    unfold voice
    split <;> simp
  rw [edges_act hs h hj hh hz hb,ht,norm_mul,hn,h.mag,one_pow,mul_one,one_mul,coin]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  rw [D_depth hs hj,div_div_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (rounding_le hs _) (sq_nonneg _)

theorem price_box (hs : s.Fit l) (hl : 0 < l) (h : Path.Geometric f (z^2))
    (hh : 2*(l+s.gap)+2*r = b+1) (hz : ‖z‖ = 1) (hb : z^b = 1) :
    form l (cover l s.C (s.D l) (s.edges l 1)) f ≤ l * s.price r l z := by
  rw [cover_eq,form,dot_self,dot,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
  apply (sum_le_sum (fun j hj => coin_box hs h (mem_range.mp hj) hh hz hb)).trans
  rw [margin_sum hs.2 _ (coin_eq s r z),price,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity : (l:ℝ) ≠ 0)]

end
end Spec
end DigitCover.Rim

namespace DigitCover.Rim.Spec
noncomputable section
open Finset
open scoped ComplexConjugate
variable {s : Spec} {l r L : ℕ} {z : ℂ}

theorem pow_re (hz : ‖z‖ = 1) (k : ℕ) : |(z^k).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow,hz,one_pow])

theorem flow_re (hz : ‖z‖ = 1) (s : Spec) (r j i : ℕ) (hi : i < s.n) :
    -2 ≤ (flow s.gap r s.n (i+1) z).re ∧
    (flow s.gap r s.n (i+1) z).re ≤ (flow s.gap r j (i+1) z).re := by
  have ha := abs_le.mp (pow_re hz (2*(i+1)))
  have hb := abs_le.mp (pow_re hz (tw (i+1) r))
  simp only [flow,ite_eq_right (by omega : ¬s.n < i+1),ite_eq_right (by omega : ¬s.n+s.gap < i+1),
    ← map_pow,add_zero,Complex.add_re,Complex.conj_re]
  split_ifs <;> first | omega | (simp only [show (2:ℂ).re = 2 by norm_num,Complex.zero_re,Complex.conj_re]
                                  <;> constructor <;> linarith only [ha.1,ha.2,hb.1])

theorem chord_re (hs : s.Fit l) (hz : ‖z‖ = 1) (r j : ℕ) :
    -(1/2:ℝ) ≤ (s.chord r s.n z).re ∧ (s.chord r s.n z).re ≤ (s.chord r j z).re := by
  simp only [chord,Complex.re_sum,Complex.re_ofReal_mul]
  constructor
  · apply le_trans (b:=∑ i ∈ range s.n, s.v i * (-2))
    · have hh : (Abacus.codeSum s.u s.n:ℝ) ≤ 249 := by exact_mod_cast hs.1
      rw [Abacus.cs_def,Nat.cast_sum] at hh
      simp only [v,← sum_mul,← sum_div]
      linarith only [hh]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (flow_re hz s r j i (mem_range.mp hi)).1 (s.v_nn i)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (flow_re hz s r j i (mem_range.mp hi)).2 (s.v_nn i)

theorem chord_im (s : Spec) (r : ℕ) (z : ℂ) : (s.chord r s.n z).im = 0 := by
  rw [chord,Complex.im_sum]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  simp only [Complex.im_ofReal_mul,flow,ite_eq_right (by omega : ¬s.n < i+1),
    ite_eq_right (by omega : ¬s.n+s.gap < i+1),← map_pow,add_zero,
    Complex.add_im,Complex.conj_im,add_neg_cancel,mul_zero]

theorem rounding_mid (s : Spec) : s.rounding s.n = 100000 := by
  rw [rounding,tab,drift_zero (le_refl s.n)]
theorem rounding_one (hs : s.Fit l) (j : ℕ) :
    (1:ℝ) ≤ s.rounding j/100000 := by
  apply le_trans _ (rounding_le hs j)
  rw [one_le_div (by exact_mod_cast tab_pos hs j : 0 < (s.tab j:ℝ))]
  exact_mod_cast (show s.tab j ≤ 1000 from Nat.sub_le _ _)

theorem coin_mid (hs : s.Fit l) (hz : ‖z‖ = 1) (r j : ℕ) :
    s.coin r s.n z ≤ s.coin r j z := by
  obtain ⟨h₁,h₂⟩ := chord_re hs hz r j
  have hh := mul_nonneg (sub_nonneg.mpr h₂)
    (show 0 ≤ 1+(s.chord r j z).re+(s.chord r s.n z).re by linarith)
  have hx : ‖s.chord r s.n z‖^2 = (s.chord r s.n z).re^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,chord_im]; ring
  have hy := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (s.chord r j z)) 2
  rw [sq_abs] at hy
  rw [coin,coin,rounding_mid,Nat.cast_ofNat,div_self (by norm_num : (100000:ℝ) ≠ 0),mul_one,hx]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hr := le_mul_of_one_le_right (sq_nonneg ‖s.chord r j z‖) (rounding_one hs j)
  linarith only [hh,hy,hr]

theorem price_decr (hs : s.Fit l) (hz : ‖z‖ = 1) (r : ℕ)
    (hp : 0 < L) (hw : 2*s.n ≤ L) (hl : L ≤ l) :
    s.price r l z ≤ s.price r L z := by
  have he := sum_le_sum (s:=range s.n) (fun j _ => coin_mid hs hz r j)
  rw [sum_const,nsmul_eq_mul,card_range] at he
  rw [price,price,div_le_div_iff₀ (by have := hp.trans_le hl; positivity) (by positivity),
    Nat.cast_sub hs.2,Nat.cast_sub hw,Nat.cast_mul,Nat.cast_ofNat]
  have hv : (L:ℝ) ≤ l := by exact_mod_cast hl
  linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr he)]

end
end DigitCover.Rim.Spec

namespace DigitCover.Rim.Spec
open Finset Abacus
open scoped ComplexConjugate
variable {s : Spec} {r L : ℕ}
def mid (s : Spec) := 2*s.n+1
def encoded (s : Spec) (r j : ℕ) (c : Bool) (T : ℕ) :=
  codeSum (fun i => s.u i * flowNum s.mid s.gap r j (i+1) c T) s.n

def den (s : Spec) := 200000*s.base^2

def stamp (s : Spec) (r j T : ℕ) :=
  let p := s.encoded r j false T
  let q := s.encoded r j true T
  200000000*s.base * T^(s.mid+s.mid) +
    (100000000*T^s.mid)*(p+q) + (2*s.rounding j)*(p*q)

def total (s : Spec) (r L T : ℕ) :=
  (L-2*s.n)*s.stamp r s.n T + 2*codeSum (fun j => s.stamp r j T) s.n

theorem den_pos (s : Spec) : 0 < s.den := by unfold den base; positivity

theorem encoded_ok (s : Spec) (hr : r ≤ 1) (j : ℕ) (c : Bool) :
    Packed s.mid (s.encoded r j c) (fun z => 1000 * side c (s.chord r j z)) := by
  have ha (i : ℕ) (hi : i ∈ range s.n) :=
    (flow_ok (by unfold mid; rw [mem_range] at hi; omega : 2*(i+1)+1 ≤ s.mid)
      hr s.gap j c).scale (s.u i)
  apply (packed_sum ha).replace
  intro z
  cases c <;> simp only [side,ite_true,Bool.false_eq_true,ite_false,chord,map_sum,mul_sum,
    map_mul,map_div₀,map_natCast,map_ofNat,v,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    <;> apply sum_congr rfl <;> intros <;> ring

theorem stamp_scalar (s : Spec) (r j : ℕ) (z : ℂ) :
    let P := s.chord r j z
    200000000*(s.base:ℂ) + 100000000*(1000*P + 1000*conj P) +
      (2*s.rounding j)*(1000*P*(1000*conj P)) =
      ((s.den:ℝ)*s.coin r j z:ℝ) := by
  intro P
  have hp : s.base ≠ 0 := by unfold base; omega
  have hf : (s.den:ℝ)*s.coin r j z =
      200000000*s.base + 200000000000 * P.re + 2000000*s.rounding j*‖P‖^2 := by
    simp only [den,coin,C,P,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    field_simp
    <;> ring
  rw [hf]
  push_cast
  have h₁ := Complex.add_conj P
  have h₂ := Complex.mul_conj' P
  push_cast at h₁ h₂
  linear_combination (100000000000:ℂ)*h₁ + (2000000*s.rounding j:ℂ)*h₂

theorem stamp_ok (s : Spec) (hr : r ≤ 1) (j : ℕ) :
    Packed (s.mid+s.mid) (s.stamp r j)
      (fun z => ((s.den:ℝ)*s.coin r j z:ℝ)) := by
  have hp := s.encoded_ok hr j false
  have hq := s.encoded_ok hr j true
  apply (((packed_const (s.mid+s.mid) (200000000*s.base)).plus
    ((packed_const s.mid 100000000).times (hp.plus hq))).plus
    ((hp.times hq).scale (2*s.rounding j))).replace
  intro z
  simp only [side,ite_true,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
  exact s.stamp_scalar r j z

theorem total_ok (s : Spec) (hr : r ≤ 1) (hL : 0 < L) :
    Packed (s.mid+s.mid) (s.total r L)
      (fun z => (((L*s.den:ℕ):ℝ)*s.price r L z:ℝ)) := by
  apply (((s.stamp_ok hr s.n).scale (L-2*s.n)).plus
    ((packed_sum (n:=s.n) (fun i _ => s.stamp_ok hr i)).scale 2)).replace
  intro z
  simp only [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1
  rw [price,Nat.cast_mul,← mul_sum]
  field_simp
  <;> ring

end DigitCover.Rim.Spec
