import Conjectures.Goldbach.KcTargetThm113Powers.TypeICombined

namespace GoldbachPreparation.TypeIIBoxes
open Finset Filter TypeICombined
open scoped Classical
noncomputable section

abbrev Axis := ℕ × ℕ
abbrev Box := Axis × Axis
def idx (n : ℕ) : Axis := (Nat.log 2 n,8*n/2^(Nat.log 2 n))
def key (t : ℕ × ℕ) : Box := (idx t.1,idx t.2)
def bottom (b : Axis) : ℝ := b.2*(2:ℝ)^b.1/8
def top (b : Axis) : ℝ := (b.2+1)*(2:ℝ)^b.1/8
def active (N : ℕ) := ((Ioc (Ucut N) N) ×ˢ (Ioc (Vcut N) N)).filter
  (fun t => N ≤ 4*(t.1*t.2) ∧ 4*(t.1*t.2) ≤ 3*N)
def boxes (N : ℕ) := (active N).image key
def side (minN maxN : ℕ) (b : Axis) := (Ioc minN maxN).filter (fun n => idx n=b)

/-- Every nonempty subinterval has one of eight possible ticks and width
at most one eighth of its lower endpoint. -/
lemma axis_facts {n : ℕ} (hn : 0<n) :
    8 ≤ (idx n).2 ∧ (idx n).2 < 16 ∧
    0 < bottom (idx n) ∧ bottom (idx n) ≤ n ∧ (n:ℝ)<top (idx n) ∧
    top (idx n) ≤ (9/8:ℝ)*bottom (idx n) := by
  let P := 2^Nat.log 2 n
  let t := 8*n/P
  have pp : 0 < P := by dsimp [P]; positivity
  have lo : P ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hi : n < P*2 := by simpa [P,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have tl : 8 ≤ t := (Nat.le_div_iff_mul_le pp).mpr (Nat.mul_le_mul_left 8 lo)
  have th : t < 16 := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
  have lt : t*P ≤ 8*n := Nat.div_mul_le_self .. 
  have ut : 8*n < (t+1)*P := (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self t)
  have br : bottom (idx n) = (t:ℝ)*P/8 := by simp [bottom,idx,P,t]
  have tr : top (idx n) = ((t:ℝ)+1)*P/8 := by simp [top,idx,P,t]
  rw [br,tr]
  have pr : (0:ℝ)<P := by exact_mod_cast pp
  have trl : (8:ℝ)≤t := by exact_mod_cast tl
  refine ⟨tl,th,by positivity,?_,?_,?_⟩
  · apply (div_le_iff₀ (by norm_num)).mpr
    have l : (t:ℝ)*P ≤ 8*n := by exact_mod_cast lt
    linarith
  · apply (lt_div_iff₀ (by norm_num)).mpr
    have u : (8:ℝ)*n < (t+1)*P := by exact_mod_cast ut
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr trl) pr.le]

lemma exponent_range {N : ℕ} {t : ℕ × ℕ} (hN : 0<N) (ht : t ∈ active N) :
    let k := (idx t.1).1
    let j := (idx t.2).1
    let K := Nat.log 2 N
    k+j ≤ K ∧ K < k+j+4 := by
  obtain ⟨hm,hc,hr⟩ := Finset.mem_filter.mp ht
  have hpair := Finset.mem_product.mp hm
  have dp := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hpair.1).1
  have rp := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hpair.2).1
  let k := Nat.log 2 t.1
  let j := Nat.log 2 t.2
  have dl : 2^k ≤ t.1 := Nat.pow_log_le_self 2 dp.ne'
  have rl : 2^j ≤ t.2 := Nat.pow_log_le_self 2 rp.ne'
  have du : t.1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ru : t.2 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have mn : t.1*t.2 ≤ N := by omega
  have prod : t.1*t.2 < 2^(k+j+2) := by
    convert (Nat.mul_lt_mul_of_lt_of_lt du ru) using 1
    rw [← pow_add]; congr 1; omega
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul dl rl).trans mn
  · change Nat.log 2 N < k+j+4
    by_contra! hz
    have e : 2^(k+j+4) ≤ N := (Nat.pow_le_pow_right (by decide : 0<2) hz).trans (Nat.pow_log_le_self 2 hN.ne')
    have id : 2^(k+j+4) = 2^(k+j+2)*4 := by rw [show k+j+4=k+j+2+2 by omega,pow_add]; norm_num
    rw [id] at e
    omega

private def codes (N : ℕ) :=
  range (Nat.log 2 N+1) ×ˢ (range 4 ×ˢ (Ico 8 16 ×ˢ Ico 8 16))
private def decode (N : ℕ) (i : ℕ × ℕ × ℕ × ℕ) : Box :=
  ((i.1,i.2.2.1),(Nat.log 2 N-i.1-i.2.1,i.2.2.2))

theorem boxes_card {N : ℕ} (hN : 0<N) : (boxes N).card ≤ 256*(Nat.log 2 N+1) := by
  have sub : boxes N ⊆ (codes N).image (decode N) := by
    intro b hb; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨m,_,_⟩ := Finset.mem_filter.mp ht
    have d := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_product.mp m).1).1)
    have r := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_product.mp m).2).1)
    obtain ⟨le,lt⟩ := exponent_range hN ht
    let k := (idx t.1).1
    let j := (idx t.2).1
    let K := Nat.log 2 N
    change k+j ≤ K at le
    change K < k+j+4 at lt
    refine Finset.mem_image.mpr ⟨(k,K-(k+j),(idx t.1).2,(idx t.2).2),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_product.mpr ⟨
        Finset.mem_range.mpr (by change K-(k+j)<4; omega),Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨d.1,d.2.1⟩,
        Finset.mem_Ico.mpr ⟨r.1,r.2.1⟩⟩⟩⟩
    · have eq : K-k-(K-(k+j)) = j := by omega
      change ((k,(idx t.1).2),(K-k-(K-(k+j)),(idx t.2).2)) = _
      rw [eq]; rfl
  apply ((Finset.card_le_card sub).trans Finset.card_image_le).trans_eq
  simp [codes,Nat.mul_comm]

theorem boxes_card_log {N : ℕ} (hN : 0 < N) :
    ((boxes N).card : ℝ) ≤ 256*(Real.log N/Real.log 2+1) := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^Nat.log 2 N)
    (show (2:ℝ)^Nat.log 2 N ≤ (N:ℝ) by exact_mod_cast (Nat.pow_log_le_self 2 hN.ne'))
  rw [Real.log_pow] at h
  have bound := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr h
  apply (show ((boxes N).card : ℝ) ≤ 256*((Nat.log 2 N:ℕ)+1:ℝ) by exact_mod_cast boxes_card hN).trans
  gcongr

theorem box_shape {N : ℕ} {b : Box} (hb : b ∈ boxes N) :
    0 < bottom b.1 ∧ 0 < bottom b.2 ∧ top b.1 ≤ (9/8:ℝ)*bottom b.1 ∧
    top b.2 ≤ (9/8:ℝ)*bottom b.2 ∧ top b.1 * top b.2 ≤ (243/256:ℝ)*N := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hm,_,hr⟩ := Finset.mem_filter.mp ht
  have dh := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_product.mp hm).1).1)
  have rh := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_product.mp hm).2).1)
  rcases dh with ⟨_,_,dp,dl,du,dtop⟩
  rcases rh with ⟨_,_,rp,rl,ru,rtop⟩
  refine ⟨dp,rp,dtop,rtop,?_⟩
  have upper : 4*((t.1:ℝ)*t.2) ≤ 3*N := by exact_mod_cast hr
  have d1 := dtop.trans (mul_le_mul_of_nonneg_left dl (by norm_num))
  have r1 := rtop.trans (mul_le_mul_of_nonneg_left rl (by norm_num))
  have h := mul_le_mul d1 r1 (show 0 ≤ top (idx t.2) by linarith) (by positivity)
  change top (idx t.1)*top (idx t.2) ≤ _
  linarith only [h,upper]

/-- Exact partition into whole (Cartesian product) small boxes. The input
weight can have any signs or complex phases; only its support is restricted. -/
theorem sum_boxes {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R)
    (hs : ∀ d ∈ Ioc (Ucut N) N, ∀ r ∈ Ioc (Vcut N) N,
      ¬(N ≤ 4*(d*r) ∧ 4*(d*r) ≤ 3*N) → f d r=0) :
    (∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N, f d r) =
      ∑ b ∈ boxes N, ∑ d ∈ side (Ucut N) N b.1, ∑ r ∈ side (Vcut N) N b.2, f d r := by
  let par := (Ioc (Ucut N) N) ×ˢ (Ioc (Vcut N) N)
  let F (t : ℕ × ℕ) := f t.1 t.2
  have van {t : ℕ × ℕ} (ht : t ∈ par) (hn : t ∉ active N) : F t=0 := by
    apply hs _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2
    exact fun hc => hn (Finset.mem_filter.mpr ⟨ht,hc⟩)
  have fiber b : (active N).filter (fun t => key t=b) ⊆
      side (Ucut N) N b.1 ×ˢ side (Vcut N) N b.2 := by
    intro t ht
    obtain ⟨hact,he⟩ := Finset.mem_filter.mp ht
    have h := Finset.mem_product.mp (Finset.mem_filter.mp hact).1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h.1,congrArg Prod.fst he⟩,
      Finset.mem_filter.mpr ⟨h.2,congrArg Prod.snd he⟩⟩
  rw [← Finset.sum_product (f := F)]
  change ∑ t ∈ par, F t = _
  rw [← Finset.sum_subset (show active N ⊆ par from Finset.filter_subset ..) (fun _ ht hn => van ht hn)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := boxes N) (fun t ht => Finset.mem_image.mpr ⟨t,ht,rfl⟩) F]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_product (f := F)]
  apply Finset.sum_subset (fiber b)
  intro t ht hn
  obtain ⟨hd,hr⟩ := Finset.mem_product.mp ht
  obtain ⟨hd,keyd⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,keyr⟩ := Finset.mem_filter.mp hr
  exact van (Finset.mem_product.mpr ⟨hd,hr⟩)
    (fun ht => hn (Finset.mem_filter.mpr ⟨ht,Prod.ext keyd keyr⟩))

lemma side_range {n lo hi : ℕ} {b : Axis} (hn : n ∈ side lo hi b) :
    bottom b ≤ n ∧ (n:ℝ) < top b := by
  obtain ⟨h,e⟩ := Finset.mem_filter.mp hn
  have f := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp h).1)
  rw [← e]
  exact ⟨f.2.2.2.1,f.2.2.2.2.1⟩

/-- The full box is separated from the N-singularity, and every endpoint
lies within the band [N^0.03,N^0.97] required of a bilinear estimate. -/
theorem box_ranges : ∀ᶠ N : ℕ in atTop, ∀ b ∈ boxes N,
    (N:ℝ)^(3/100:ℝ) ≤ bottom b.1 ∧ (N:ℝ)^(3/100:ℝ) ≤ bottom b.2 ∧
    top b.1 ≤ (N:ℝ)^(97/100:ℝ) ∧ top b.2 ≤ (N:ℝ)^(97/100:ℝ) ∧
    top b.1*top b.2 ≤ (1-(1/32:ℝ))*(N:ℝ) := by
  have gr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [gr.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with N h2 hN
  change 2 ≤ (N:ℝ)^(3/100:ℝ) at h2
  have oneN : (1:ℝ)≤N := by exact_mod_cast hN
  have np : (0:ℝ)<N := by linarith
  intro b hb
  have bs := box_shape hb
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  have pair := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
  have du := (Finset.mem_Ioc.mp pair.1).1
  have ru := (Finset.mem_Ioc.mp pair.2).1
  have df := axis_facts ((Nat.zero_le _).trans_lt du)
  have rf := axis_facts ((Nat.zero_le _).trans_lt ru)
  have dcut : (N:ℝ)^(3/50:ℝ) < t.1 := (Nat.floor_lt (by positivity)).mp du
  have rcut : (N:ℝ)^(3/50:ℝ) < t.2 :=
    (Real.rpow_le_rpow_of_exponent_le oneN (by norm_num : (3/50:ℝ) ≤ 2/5)).trans_lt
       ((Nat.floor_lt (by positivity)).mp ru)
  have square : (N:ℝ)^(3/50:ℝ) = ((N:ℝ)^(3/100:ℝ))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul np.le]; norm_num
  have lowD : (N:ℝ)^(3/100:ℝ) ≤ bottom (idx t.1) := by
    have v := df.2.2.2.2.1.trans_le df.2.2.2.2.2
    nlinarith only [v,dcut,square,h2,sq_nonneg ((N:ℝ)^(3/100:ℝ)-2)]
  have lowR : (N:ℝ)^(3/100:ℝ) ≤ bottom (idx t.2) := by
    have v := rf.2.2.2.2.1.trans_le rf.2.2.2.2.2
    nlinarith only [v,rcut,square,h2,sq_nonneg ((N:ℝ)^(3/100:ℝ)-2)]
  have bound : top (idx t.1)*top (idx t.2) ≤ (N:ℝ) := bs.2.2.2.2.trans (by nlinarith only [np])
  have Dmos := (df.2.2.2.1.trans df.2.2.2.2.1.le)
  have Rmos := (rf.2.2.2.1.trans rf.2.2.2.2.1.le)
  have eq : (N:ℝ)^(97/100:ℝ)*(N:ℝ)^(3/100:ℝ) = N := by rw [← Real.rpow_add np]; norm_num
  have calcUp {x y : ℝ} (hxy : x*y≤N) (xp : 0≤x) (yl : (N:ℝ)^(3/100:ℝ) ≤ y) :
      x ≤ (N:ℝ)^(97/100:ℝ) := by
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos np _)).mp
      (((mul_le_mul_of_nonneg_left yl xp).trans hxy).trans_eq eq.symm)
  exact ⟨lowD,lowR,calcUp bound (df.2.2.1.le.trans Dmos) (lowR.trans Rmos),
    calcUp ((mul_comm ..).trans_le bound) (rf.2.2.1.le.trans Rmos) (lowD.trans Dmos),
    bs.2.2.2.2.trans (by nlinarith only [np])⟩

theorem side_eq_interval {lo hi : ℕ} {b : Axis} (h8 : 8 ≤ b.2) (h16 : b.2 < 16) :
    side lo hi b = (Ioc lo hi).filter (fun n : ℕ => bottom b ≤ (n:ℝ) ∧ (n:ℝ) < top b) := by
  ext n
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,side_range h⟩
  · intro h
    obtain ⟨hmem,hlo,hhi⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hmem,?_⟩
    let P := 2^b.1
    have hp : 0<P := by dsimp [P]; positivity
    have l : b.2*P ≤ n*8 := by
      exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mp hlo
    have u : n*8 < (b.2+1)*P := by
      exact_mod_cast (lt_div_iff₀ (by norm_num : (0:ℝ)<8)).mp hhi
    have pl : P ≤ n := by have e := (Nat.mul_le_mul_right P h8).trans l; omega
    have pu : n < 2^(b.1+1) := by
      have e := u.trans_le (Nat.mul_le_mul_right P (show b.2+1 ≤ 16 by omega))
      rw [pow_succ]
      change n<P*2
      omega
    have logeq := Nat.log_eq_of_pow_le_of_lt_pow pl pu
    apply Prod.ext logeq
    change 8*n/2^(Nat.log 2 n)=b.2
    rw [logeq]
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm n 8] using u)
    · apply (Nat.le_div_iff_mul_le hp).mpr
      simpa [Nat.mul_comm n 8] using l

theorem box_ticks {N : ℕ} {b : Box} (hb : b ∈ boxes N) :
    (8 ≤ b.1.2 ∧ b.1.2 < 16) ∧ (8 ≤ b.2.2 ∧ b.2.2 < 16) := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  have p := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
  have d := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp p.1).1)
  have r := axis_facts ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp p.2).1)
  exact ⟨⟨d.1,d.2.1⟩,r.1,r.2.1⟩

/-- A uniform spectral estimate on one small box costs only a single
logarithm on reassembly. -/
theorem sum_norm_le {N : ℕ} (hN : 0<N) (f : ℕ → ℕ → ℂ)
    (hs : ∀ d ∈ Ioc (Ucut N) N, ∀ r ∈ Ioc (Vcut N) N,
      ¬(N ≤ 4*(d*r) ∧ 4*(d*r) ≤ 3*N) → f d r=0) {E : ℝ} (hE : 0≤E)
    (hbox : ∀ b ∈ boxes N, ‖∑ d ∈ side (Ucut N) N b.1, ∑ r ∈ side (Vcut N) N b.2, f d r‖ ≤ E) :
    ‖∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N, f d r‖ ≤
      256*(Real.log N/Real.log 2+1)*E := by
  rw [sum_boxes N f hs]
  exact ((norm_sum_le ..).trans (Finset.sum_le_sum hbox)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (boxes_card_log hN) hE)

end
end GoldbachPreparation.TypeIIBoxes
