import Conjectures.Goldbach.PcDigitDiffProjection.Ground

namespace DigitCover.Op
noncomputable section
open Finset Real
variable {h b d k n : ℕ} {p : Board h} {μ : Fin h → ℕ → ℝ}

def quota (u : Site) (b q : ℕ) (w : ℕ → ℝ) :=
  (∑ y ∈ u.right, w y)^q ≤ ((u.left.card:ℝ) * u.right.card)^q *
    ((b:ℝ)^(484/1000:ℝ) * (if u.pin then (b:ℝ)^(q+1) else 1))

def index (k : ℕ) := 1 + (k:ℝ)⁻¹
theorem index_pos (k : ℕ) : 0 < index k := by unfold index; positivity

theorem cost_product (hc : ∀ j, (incidence (p j) d (μ j)).gain b (index k))
    (ht : ∀ j, quota (p j) b (k+1) (μ j)) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U) :
    (∏ j, ∑ y ∈ (p j).right, μ j y)^(k+1) ≤
      ((box p).card:ℝ)^(k+1) * ((b:ℝ)^(484/1000:ℝ))^h * ((b:ℝ)^(k+1+1))^U.card := by
  have he := prod_le_prod₀ (s:=univ)
    (fun j _ => pow_nonneg (sum_nonneg
      (show ∀ y ∈ (p j).right, 0 ≤ μ j y from (hc j).1)) (k+1)) (fun j _ => ht j)
  have hr : (∏ j, if (p j).pin then (b:ℝ)^(k+1+1) else 1) = ((b:ℝ)^(k+1+1))^U.card := by
    have e : univ.filter (fun j => (p j).pin = true) = U := by ext; simp [hf]
    rw [prod_ite,e,prod_const,prod_const_one,mul_one]
  rw [prod_pow,prod_mul_distrib,prod_mul_distrib,hr,
    prod_const,card_univ,Fintype.card_fin,prod_pow,prod_mul_distrib] at he
  rw [box,card_product,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_prod,mul_assoc]
  exact he

theorem size_power (hk : 0 < k) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) : size (index k) n a ^ (k+1) =
      (∑ i ∈ range n, a i ^ index k)^k := by
  have hpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hs := sum_nonneg (s:=range n) (fun i _ => rpow_nonneg (ha i) (index k))
  rw [size, ← rpow_mul_natCast hs, show (index k)⁻¹ * ↑(k+1:ℕ) = ↑k by
    rw [← div_eq_inv_mul,div_eq_iff (index_pos k).ne',index]
    push_cast
    field_simp,
    rpow_natCast]

theorem size_control (hk : 0 < k) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    {B L : ℝ} (hB : ∑ i ∈ range n, a i ≤ B)
    (hm : ∀ i ∈ range n, a i ≤ L) (hL : 0 ≤ L) :
    size (index k) n a ^ (k+1) ≤ B^k * L := by
  have he : ∑ i ∈ range n, a i^index k ≤ B * L^(k:ℝ)⁻¹ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hB (rpow_nonneg hL (k:ℝ)⁻¹))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [index,rpow_add_of_nonneg (ha i) (by norm_num) (by positivity),rpow_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (ha i) (hm i hi) (by positivity)) (ha i)
  rw [size_power hk a ha]
  apply (pow_le_pow_left₀ (sum_nonneg fun i _ => rpow_nonneg (ha i) _) he k).trans_eq
  rw [mul_pow,← Real.rpow_natCast (L^(k:ℝ)⁻¹),rpow_inv_rpow hL (by positivity)]

theorem apply_gain (hb : 0 < b) (hk : 0 < k) (hp : ∀ j, (p j).Good b)
    (hc : ∀ j, (incidence (p j) d (μ j)).gain b (index k))
    {F G : ℕ → ℂ} {B L M : ℝ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ L)
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B)
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ M) :
    energy p b d F G ^ (k+1) ≤
      B^k * (L^2 * ((∏ j, ∑ y ∈ (p j).right, μ j y)^(k+1) * (M^2)^(k+1))) * (1:ℝ)^(k+1) := by
  rw [← parsevalFt (pow_pos hb _) F] at h₂
  have hh := size_control hk (fun i => ‖ft (b^h) F i‖^2) (fun _ => sq_nonneg _) h₂
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hm i hi) 2) (sq_nonneg _)
  have hpos : 0 ≤ ∏ j, ∑ y ∈ (p j).right, μ j y :=
    prod_nonneg fun j _ => sum_nonneg (hc j).1
  apply (pow_le_pow_left₀ (energy_nonneg ..)
    (incidence_bound hb hp (index_pos k) hc F G hg) (k+1)).trans
  rw [mul_pow,mul_pow _ (M^2), one_pow,mul_one,← mul_assoc (B^k)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem op_bound {B : ℝ} (hB : 0 < B) (hb : 100 ≤ b) (hk : 0 < k) (hk' : k ≤ 14)
    (hp : ∀ j, (p j).Good b)
    (hc : ∀ j, (incidence (p j) d (μ j)).gain b (index k))
    (ht : ∀ j, quota (p j) b (k+1) (μ j))
    (U : Finset (Fin h)) (hf : ∀ j, (p j).pin = true ↔ j ∈ U) (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ)) :
    output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  have hh := combine_prices hB (Nat.cast_nonneg (α:=ℝ) (box p).card) (exp_pos _).le
    (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (b^h)) (1/50000:ℝ))
    (apply_gain (by omega : 0 < b) hk hp hc hm h₂ hg)
    (by rw [one_pow,one_mul]; exact cost_product hc ht U hf) (gain_tariff hb hu hk')
  rcases (Nat.cast_nonneg (α:=ℝ) (box p).card).eq_or_lt with he|he
  · rw [output,← he,inv_zero,zero_mul]
    positivity
  rw [output,inv_mul_le_iff₀ he]
  exact (pow_le_pow_iff_left₀ (energy_nonneg ..) (by positivity) (Nat.succ_ne_zero k)).mp hh

end
end DigitCover.Op

namespace DigitCover
noncomputable section
open Finset

variable {α β : Type} {q b d : ℕ} {p : Site}

theorem one_input (x : α) (u : β) (δ : α → ℤ) (b q : ℕ) :
    sound b q (⟨{x},{u},δ,fun _ _ => 1,fun _ => b⟩ : Stage α β) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _,?_⟩
  intro ι I F
  simp [tone,norm_mul,e_norm']

def pinChannel (u : β) (b : ℕ) : Channel β :=
  ⟨{u},fun _ _ => 1,fun _ _ => 1,fun _ => b⟩

theorem labels_pin (hp : p.pin = true) (d : ℕ) :
    p.labels d = {(0,0,0)} := by
  simp [Site.labels,Site.left,Site.right,Site.lab,hp]

theorem pieces_pin (hp : p.pin = true) (d : ℕ) :
    p.pieces d (0,0,0) = {p.a'} := by
  simp [Site.pieces,Site.left,Site.right,Site.lab,hp]

theorem pin_ok (u : β) (hp : p.pin = true) (b d q : ℕ) :
    (pinChannel u b).Admissible p b d q := by
  constructor
  · intro z hz y hy
    rw [labels_pin hp,mem_singleton] at hz
    rw [Site.right,ite_eq_left hp] at hy
    simp [pinChannel,hz,pieces_pin hp,hy]
  · constructor
    · intro z _
      simp only [Channel.keyStage]
      positivity
    intro ι I F
    simp [Channel.keyStage,pinChannel,labels_pin hp,pieces_pin hp,tone,norm_mul,e_norm']
  · unfold Channel.pointStage
    rw [Site.right,ite_eq_left hp]
    exact one_input p.a' u _ _ _

theorem pin_tariff (u : β) (hb : 100 ≤ b) (hp : p.pin = true) (q : ℕ) :
    tariff b q (pinChannel u b) p := by
  simp only [tariff,expense,Site.left,Site.right,hp,ite_true,pinChannel,sum_singleton,
    card_singleton,Nat.cast_one,one_mul,one_pow,← pow_succ]
  exact le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num))

end
end DigitCover

namespace DigitCover.Op
noncomputable section
open Finset Real
variable {b d k : ℕ} {p : Site}

def factor (b k : ℕ) := (b:ℝ)^((↑(k+1:ℕ):ℝ)⁻¹)
def pinCost (b k : ℕ) := (b:ℝ) * factor b k

theorem conj_index (hk : 0 < k) : (index k).HolderConjugate (↑(k+1:ℕ)) := by
  have h : 0 < (k:ℝ) := by positivity
  rw [holderConjugate_iff,index]
  push_cast
  exact ⟨by simp [h], by field_simp⟩

theorem sum_bound (hk : 0 < k) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ range b, a i ≤ size (index k) b a * factor b k := by
  have he := Real.inner_le_Lp_mul_Lq_of_nonneg (range b) (f:=a) (g:=fun _ => (1:ℝ))
    (conj_index hk) (fun i _ => ha i) (fun _ _ => by norm_num)
  simpa [size,factor,one_div] using he

theorem finite_bound (b : ℕ) (x : ℕ → ℂ) :
    ‖∑ i ∈ range b, x i‖^2 ≤ (b:ℝ) * ∑ i ∈ range b, ‖x i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq (range b) (fun _ => (1:ℝ)) (fun i => ‖x i‖)

theorem pin_gain (hk : 0 < k) (hp : p.pin = true) (b d : ℕ) :
    (incidence p d (fun _ => pinCost b k)).gain b (index k) := by
  constructor
  · intro y _
    change 0 ≤ pinCost b k
    unfold pinCost factor
    positivity
  intro ι υ I J G V a ha hv t
  have he (i : ℕ) (hi : i ∈ range b) :
      (∑ v ∈ J, ‖V i p.a' v‖^2) ≤ a i * ∑ x ∈ I, ‖G p.a' x‖^2 := by
    simpa [incidence,Site.right,hp] using hv i hi (fun _ => 1)
  simp only [incidence,Site.right,hp,ite_true,labels_pin hp,sum_singleton]
  apply (sum_le_sum fun v _ => finite_bound b _).trans
  rw [← mul_sum,sum_comm]
  simp only [Model.entry, pieces_pin hp,mem_singleton,ite_true,card_singleton,Nat.cast_one,
    sqrt_one,Complex.ofReal_one,inv_one,norm_mul,tone,e_norm',one_mul]
  have hl := sum_le_sum he
  rw [← sum_mul] at hl
  apply (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right
    (sum_bound hk a ha) (sum_nonneg fun _ _ => sq_nonneg _))) (Nat.cast_nonneg b)).trans_eq
  rw [pinCost]
  ring

theorem pin_quota (hb : 100 ≤ b) (hp : p.pin = true) (k : ℕ) :
    quota p b (k+1) (fun _ => pinCost b k) := by
  have h : factor b k ^ (k+1) = (b:ℝ) := by
    rw [factor,← rpow_natCast (_^(_ : ℝ)),rpow_inv_rpow (by positivity) (by positivity)]
  simp only [quota,Site.left,Site.right,hp,ite_true,sum_singleton,card_singleton,Nat.cast_one,
    one_mul,one_pow,pinCost,mul_pow,h,← pow_succ]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num))

end
end DigitCover.Op

namespace DigitCover
noncomputable section
open Finset
variable {α β : Type} {b : ℕ}

def separated (b : ℕ) (s : Stage α β) (k : β) :=
  ∃ (D : Finset α) (v : α → ℕ) (c : ℤ), D ⊆ s.inputs ∧
    (∀ x ∈ s.inputs, x ∉ D → s.coef x k = 0) ∧
    (∀ x ∈ D, s.charge x + c = v x) ∧
    (∀ x ∈ D, v x < b) ∧ Set.InjOn v ↑D

theorem sep_sq (hb : 0 < b) (s : Stage α β) (k : β) (hk : separated b s k)
    (F : α → ℂ) :
    ∑ i ∈ range b, ‖∑ x ∈ s.inputs, F x * (tone b i (s.charge x) * s.coef x k)‖^2 =
    b * ∑ x ∈ s.inputs, ‖s.coef x k‖^2 * ‖F x‖^2 := by
  obtain ⟨D,v,c,hd,hz,he,hl,hi⟩ := hk
  let A := fun x => s.coef x k * F x
  calc
    _ = ∑ i ∈ range b, ‖transform b D v A i‖ ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_subset hd (fun x hx hn => by rw [hz x hx hn,mul_zero,mul_zero])]
      have hh : transform b D v A i =
          (∑ x ∈ D, F x * (tone b i (s.charge x) * s.coef x k)) * tone b i c := by
        rw [transform,sum_mul]
        apply sum_congr rfl
        intro x hx
        have eq : e (-((i:ℝ) * ↑(v x) / b)) = tone b i (s.charge x) * tone b i c := by
          have ex : (s.charge x:ℝ) + c = v x := by exact_mod_cast he x hx
          rw [tone,tone,← e_add',← ex]
          congr 1
          ring
        rw [eq]
        unfold A
        ring
      rw [hh,norm_mul,show ‖tone b i c‖ = 1 from e_norm' _,mul_one]
    _ = _ := by
      rw [transform_sq hb D v A hl hi]
      simp only [A,norm_mul,mul_pow]
      rw [sum_subset hd (fun x hx hn => by simp [hz x hx hn])]

theorem sep_sound (hb : 0 < b) (s : Stage α β)
    (hs : ∀ k ∈ s.outputs, separated b s k)
    (hc : ∀ x ∈ s.inputs, b * ∑ k ∈ s.outputs, ‖s.coef x k‖^2 ≤ s.fee x) :
    sound b 1 s := by
  constructor
  · exact fun x hx => le_trans (by positivity) (hc x hx)
  intro ι I F
  simp only [pow_one]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ s.outputs, ∑ x ∈ s.inputs,
        ↑b * ‖s.coef x k‖^2 * (∑ u ∈ I, ‖F x u‖^2) := by
      apply sum_congr rfl
      intro k hk
      rw [sum_comm]
      simp_rw [sep_sq hb s k (hs k hk) (fun x => F x _),mul_sum]
      rw [sum_comm]
      simp only [mul_assoc]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (hc x hx) (by positivity)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
variable {β : Type} {p : Site} {b d : ℕ} {z : Key}

theorem labelled (hz : z ∈ p.labels d) :
    ∃ x ∈ p.left, ∃ y ∈ p.right, p.lab d x y = z := by
  obtain ⟨⟨x,y⟩,hr,rfl⟩ := mem_image.mp hz
  exact ⟨x,(mem_product.mp hr).1,y,(mem_product.mp hr).2,rfl⟩

theorem labelled_tag (hd : d = 1 ∨ d = 2) (hz : z ∈ p.labels d) : tag z ∈ tags := by
  obtain ⟨x,_,y,_,rfl⟩ := labelled hz
  exact p.tag_mem d hd

theorem sep_key (hp : p.Good b) (hd : d = 1 ∨ d = 2)
    (c : Channel β) (k : β) (t : Tag) (hc : ∀ z, tag z ≠ t → c.a z k = 0) :
    separated b (c.keyStage p b d) k := by
  refine ⟨(p.labels d).filter (fun z => tag z = t),p.shift b t,p.off b t,
    filter_subset _ _,?_,?_,?_,?_⟩
  · exact fun z hz hn => hc z fun he => hn (mem_filter.mpr ⟨hz,he⟩)
  · intro z hz
    obtain ⟨hz1,rfl⟩ := mem_filter.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := labelled hz1
    have h₁ := (p.fits b d hx hy hp).2
    have h₂ := diff_lab (d:=d) hx hy
    simp only [Channel.keyStage]
    omega
  · intro z hz
    obtain ⟨hz1,rfl⟩ := mem_filter.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := labelled hz1
    exact (p.fits b d hx hy hp).1
  intro z hz w hw he
  obtain ⟨hz,et⟩ := mem_filter.mp hz
  obtain ⟨hw,es⟩ := mem_filter.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := labelled hz
  obtain ⟨u,hu,v,hv,rfl⟩ := labelled hw
  exact p.same_lab b d hd hx hy hu hv hp (et.trans es.symm) (by rw [et,es]; exact he)

theorem sep_pt (hp : p.Good b) (c : Channel β) (k : β) :
    separated b (c.pointStage p) k := by
  refine ⟨p.right,id,0,Subset.rfl,fun _ hx hn => (hn hx).elim,fun _ _ => add_zero _,
    fun _ hy => p.right_lt b hp hy,fun _ _ _ _ h => h⟩

end
end DigitCover

namespace DigitCover.Central
noncomputable section
open Finset

def A : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2*(n:ℝ)+1)/(2*((n:ℝ)+1))) * A n

theorem A_zero : A 0 = 1 := by rw [A]
theorem A_rec (n : ℕ) : (↑(n+1:ℕ):ℝ) * A (n+1) = (n+1/2:ℝ) * A n := by
  rw [A,Nat.cast_add,Nat.cast_one]
  field_simp

theorem A_pos (n : ℕ) : 0 < A n := by
  induction n with
  | zero => rw [A_zero]; norm_num
  | succ n ih => rw [A]; positivity

theorem A_decr : Antitone A := by
  apply antitone_nat_of_succ_le
  intro n
  rw [A]
  exact mul_le_of_le_one_left (A_pos n).le ((div_le_one (by positivity)).mpr (by linarith))

theorem A_sq (n : ℕ) : A n ^ 2 ≤ 1/(3*(n:ℝ)+1) := by
  induction n with
  | zero => norm_num [A_zero]
  | succ n ih =>
    rw [A,mul_pow]
    apply (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

def total (n : ℕ) := ∑ j ∈ range (n+1), A j * A (n-j)
def moment (n : ℕ) := ∑ j ∈ range (n+1), (j:ℝ) * A j * A (n-j)

theorem double_moment (n : ℕ) : 2 * moment n = n * total n := by
  unfold moment total
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← sum_range_reflect]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [show n+1-1=n by omega, Nat.sub_sub_self h,Nat.cast_sub h]
  ring

theorem advance (n : ℕ) : 2 * moment (n+1) = (↑(n+1:ℕ):ℝ) * total n := by
  conv_lhs =>
    rw [moment,sum_range_succ',Nat.cast_zero,zero_mul,zero_mul,add_zero]
  simp_rw [A_rec, Nat.add_sub_add_right]
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← double_moment]
  unfold moment total
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem total_one (n : ℕ) : total n = 1 := by
  induction n with
  | zero => simp [total,A_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (show (↑(n+1:ℕ):ℝ) ≠ 0 by positivity)
    rw [← double_moment,advance,ih]

theorem triangle (v n : ℕ) (hv : v < n) :
    ∑ k ∈ Ico v n, A (n-1-k) * A (k-v) = 1 := by
  rw [sum_Ico_eq_sum_range,← total_one (n-1-v),total,show n-1-v+1=n-v by omega]
  apply sum_congr rfl
  intro i _
  rw [show n-1-(v+i) = n-1-v-i by omega,show v+i-v=i by omega,mul_comm]

end
end DigitCover.Central

namespace DigitCover.Central
noncomputable section
open Finset

def H (k : ℕ) := 1 + (∑ j ∈ range k, ((j:ℝ)+1)⁻¹)/3
def W (k : ℕ) := H k / ((k:ℝ)+1)
theorem H_ge (k : ℕ) : 1 ≤ H k := by
  unfold H
  exact le_add_of_nonneg_right (by positivity)
theorem H_pos (k : ℕ) : 0 < H k := lt_of_lt_of_le zero_lt_one (H_ge k)
theorem W_pos (k : ℕ) : 0 < W k := div_pos (H_pos k) (by positivity)

theorem H_le (k : ℕ) : H k ≤ (4+Real.log k)/3 := by
  have hh : ∑ j ∈ range k, ((j:ℝ)+1)⁻¹ ≤ 1 + Real.log k := by
    simpa [harmonic] using harmonic_le_one_add_log k
  rw [H]
  linarith

theorem H_next (k : ℕ) : H (k+1) = H k + ((k:ℝ)+1)⁻¹/3 := by
  rw [H,H,sum_range_succ]
  ring

theorem W_decr : Antitone W := by
  apply antitone_nat_of_succ_le
  intro k
  rw [W,W,H_next,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith only [H_ge k]

theorem sum_A_sq (k : ℕ) : ∑ j ∈ range (k+1), A j ^ 2 ≤ H k := by
  rw [sum_range_succ', A_zero,one_pow,add_comm,H]
  apply add_le_add_right
  rw [sum_div]
  apply sum_le_sum
  intro j _
  apply (A_sq (j+1)).trans
  push_cast
  field_simp
  linarith

theorem budget_point (k : ℕ) : W k * H k ≤ H (k+1)^3 - H k ^ 3 := by
  let d := ((k:ℝ)+1)⁻¹/3
  have h₁ : 0 < d := by unfold d; positivity
  have h₂ := H_pos k
  rw [W,H_next]
  calc
    _ = 3 * d * H k ^ 2 := by unfold d; rw [div_eq_mul_inv]; ring
    _ ≤ (H k + d)^3 - H k ^ 3 := by
      linarith only [show 0 ≤ 3 * d^2 * H k by positivity,show 0 ≤ d^3 by positivity]

theorem budget (b : ℕ) : ∑ k ∈ range b, W k * H k ≤ H b ^ 3 := by
  apply (sum_le_sum fun k _ => budget_point k).trans
  rw [sum_range_sub (fun k => H k ^ 3)]
  exact sub_le_self _ (pow_nonneg (H_pos 0).le _)

theorem cost_row (n : ℕ) :
    ∑ k ∈ range n, (A (n-1-k))^2 / W k ≤ (n:ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ ≤ ∑ k ∈ range (n+1), (A (n+1-1-k))^2 / W n := by
        apply sum_le_sum
        intro k hk
        exact div_le_div_of_nonneg_left (sq_nonneg _) (W_pos n)
          (W_decr (Nat.le_of_lt_succ (mem_range.mp hk)))
      _ ≤ H n / W n := by
        rw [← sum_div,sum_range_reflect (fun j => A j ^ 2)]
        exact div_le_div_of_nonneg_right (sum_A_sq n) (W_pos n).le
      _ = _ := by
        have hp := H_pos n
        rw [W,Nat.cast_add,Nat.cast_one]
        field_simp

end
end DigitCover.Central

namespace DigitCover.Central
noncomputable section
open Finset

def α (n k : ℕ) : ℂ := if k < n then ↑(A (n-1-k) / Real.sqrt (W k)) else 0
def γ (v k : ℕ) : ℂ := if v ≤ k then ↑(Real.sqrt (W k) * A (k-v)) else 0

theorem compose (v n b : ℕ) (hn : n ≤ b) :
    ∑ k ∈ range b, α n k * γ v k = if v < n then 1 else 0 := by
  have hs : Ico v n ⊆ range b := fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hn)
  rw [← sum_subset hs (f:=fun k => α n k * γ v k)]
  · split
    · rename_i hv
      rw [← Complex.ofReal_one,← triangle v n hv,Complex.ofReal_sum]
      apply sum_congr rfl
      intro k hk
      obtain ⟨hl,hr⟩ := mem_Ico.mp hk
      have hp := Real.sqrt_pos_of_pos (W_pos k)
      rw [α,γ,ite_eq_left hr,ite_eq_left hl,← Complex.ofReal_mul]
      congr 1
      field_simp
    rename_i hv
    rw [Ico_eq_empty_of_le (by omega : n ≤ v),sum_empty]
  intro k _ hn
  rw [mem_Ico] at hn
  by_cases hk : k < n
  · rw [γ,ite_eq_right (by omega : ¬ v ≤ k),mul_zero]
  rw [α,ite_eq_right hk,zero_mul]

theorem price_α (n b : ℕ) (hn : n ≤ b) :
    ∑ k ∈ range b, ‖α n k‖^2 ≤ (n:ℝ) := by
  rw [← sum_subset (range_mono hn) (f:=fun k => ‖α n k‖^2)]
  · apply le_trans _ (cost_row n)
    apply sum_le_sum
    intro k hk
    rw [α,ite_eq_left (mem_range.mp hk), Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
      Real.sq_sqrt (W_pos k).le]
  intro k _ hk
  rw [mem_range] at hk
  simp [α,hk]

theorem price_γ (k : ℕ) :
    ∑ v ∈ range (k+1), ‖γ v k‖^2 ≤ W k * H k := by
  calc
    _ = W k * ∑ v ∈ range (k+1), A (k+1-1-v)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [γ,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hv)),Complex.norm_real,
        Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (W_pos k).le,Nat.add_sub_cancel]
    _ ≤ _ := by
      rw [sum_range_reflect (fun v => A v ^ 2)]
      exact mul_le_mul_of_nonneg_left (sum_A_sq k) (W_pos k).le

end
end DigitCover.Central

namespace DigitCover.Central
noncomputable section
open Finset
variable {p : Site} {b d : ℕ}

abbrev Slot := Tag × ℕ

def synth (p : Site) (d : ℕ) (z : Key) (r : Slot) :=
  if tag z = r.1 then α (p.pieces d z).card r.2 else 0
def analyse (p : Site) (d y : ℕ) (r : Slot) :=
  if y ∈ p.domain d r.1 then γ (p.rank d r.1 y) r.2 else 0
def channel (p : Site) (b d : ℕ) : Channel Slot where
  slots := tags ×ˢ range b
  a := synth p d
  g := analyse p d
  μ y := b * ∑ r ∈ tags ×ˢ range b, ‖analyse p d y r‖^2

theorem exact_value (hp : p.Good b) (hd : d = 1 ∨ d = 2) {z : Key}
    (hz : z ∈ p.labels d) (y : ℕ) :
    ∑ r ∈ tags ×ˢ range b, synth p d z r * analyse p d y r =
      if y ∈ p.pieces d z then 1 else 0 := by
  rw [sum_product,sum_eq_single_of_mem _ (labelled_tag hd hz)]
  · by_cases hy : y ∈ p.domain d (tag z)
    · simp only [synth,analyse,ite_true,hy]
      simp only [compose _ _ _ (p.pieces_le b d hp z),p.rank_iff d hd z y hy]
    have hn := mt (p.mem_dom d (z:=z) (y:=y)) hy
    simp [analyse,hy,hn]
  intro t _ ht
  simp [synth,Ne.symm ht]

theorem synth_cost (hp : p.Good b) (hd : d = 1 ∨ d = 2) {z : Key}
    (hz : z ∈ p.labels d) :
    ∑ r ∈ tags ×ˢ range b, ‖synth p d z r‖^2 ≤ ((p.pieces d z).card:ℝ) := by
  rw [sum_product,sum_eq_single_of_mem _ (labelled_tag hd hz)]
  · simp only [synth,ite_true]
    exact price_α _ _ (p.pieces_le b d hp z)
  intro t _ ht
  simp [synth,Ne.symm ht]

theorem valid (hb : 0 < b) (hp : p.Good b) (hd : d = 1 ∨ d = 2) :
    (channel p b d).Admissible p b d 1 := by
  constructor
  · exact fun _ hz y _ => exact_value hp hd hz y
  · apply sep_sound hb
    · intro k _
      exact sep_key hp hd _ k k.1 fun z hn => by simp only [channel,synth,ite_eq_right hn]
    intro z hz
    exact mul_le_mul_of_nonneg_left (synth_cost hp hd hz) (Nat.cast_nonneg b)
  · exact sep_sound hb _ (fun k _ => sep_pt hp _ k) (fun _ _ => le_rfl)

theorem analyse_cost (p : Site) (d : ℕ) (t : Tag) (k : ℕ) :
    ∑ y ∈ p.right, ‖analyse p d y (t,k)‖^2 ≤ W k * H k := by
  let D := (p.domain d t).filter fun y => p.rank d t y ≤ k
  have hs : D ⊆ p.right := (filter_subset _ _).trans (filter_subset _ _)
  have hl : D.image (p.rank d t) ⊆ range (k+1) :=
    image_subset_iff.mpr fun _ hy => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2)
  calc
    _ = ∑ v ∈ D.image (p.rank d t), ‖γ v k‖^2 := by
      rw [sum_image ((p.rank_inj d t).mono (coe_subset.mpr (filter_subset _ _)))]
      rw [← sum_subset hs (f:=fun y => ‖analyse p d y (t,k)‖^2)]
      · apply sum_congr rfl
        intro y hy
        exact congrArg (fun z : ℂ => ‖z‖^2) (ite_eq_left (mem_filter.mp hy).1)
      intro y _ hy
      by_cases h : y ∈ p.domain d t
      · have hn : ¬p.rank d t y ≤ k := fun e => hy (mem_filter.mpr ⟨h,e⟩)
        simp [analyse,h,γ,hn]
      simp [analyse,h]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hl (by intros; positivity)).trans (price_γ k)

theorem total_cost (p : Site) (b d : ℕ) :
    ∑ y ∈ p.right, (channel p b d).μ y ≤ b * (4 * H b ^ 3) := by
  simp only [channel,← mul_sum,sum_product]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ tags, H b ^ 3 := by
      apply sum_le_sum
      intro t _
      rw [sum_comm]
      exact (sum_le_sum (fun k _ => analyse_cost p d t k)).trans (budget b)
    _ = _ := by simp [tags]

end
end DigitCover.Central

namespace DigitCover.Central
noncomputable section
open Finset Real
variable {b d : ℕ} {p : Site}

theorem power_lower (hb : 2^21 ≤ b) :
    51/5 ≤ (b:ℝ)^(4/25:ℝ) := by
  have hh : (2:ℝ)^21 ≤ b := by exact_mod_cast hb
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hh (by norm_num : 0 ≤ (4/25:ℝ)))
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 25 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (4/25:ℝ) * ↑(25:ℕ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem profile_le (hb : 2^21 ≤ b) :
    H b ≤ 61/100 * (b:ℝ)^(4/25:ℝ) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have h := log_le_sub_one_of_pos (by positivity : 0 < ((b:ℝ)/2^21)^(4/25:ℝ))
  rw [log_rpow (by positivity), log_div (by positivity) (by positivity), log_pow,
    Real.div_rpow (by positivity) (by positivity)] at h
  have he : (51/5:ℝ) ≤ ((2:ℝ)^21)^(4/25:ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using power_lower (b:=2^21) le_rfl
  have hd := div_le_div_of_nonneg_left (by positivity : 0 ≤ (b:ℝ)^(4/25:ℝ))
    (by norm_num) he
  push_cast at h
  linarith only [h, Real.log_two_lt_d9, H_le b, power_lower hb, hd]

theorem scale (hb : 2^21 ≤ b) :
    4 * H b ^ 3 ≤ (24/25:ℝ)^2 * (b:ℝ)^(484/1000:ℝ) := by
  have h := H_pos b
  calc
    _ ≤ 4 * (61/100 * (b:ℝ)^(4/25:ℝ))^3 := by gcongr; exact profile_le hb
    _ = 4 * (61/100)^3 * (b:ℝ)^((4/25:ℝ) * (3:ℕ)) := by
      rw [mul_pow,mul_assoc,rpow_mul_natCast (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num)

theorem price (hb : 2^21 ≤ b) (hn : p.pin ≠ true) (hm : 24 * b ≤ 25 * p.m) :
    tariff b 1 (channel p b d) p := by
  have ht := total_cost p b d
  simp only [tariff,expense,Site.left,Site.right,ite_eq_right hn,pow_one,mul_one,
    Nat.card_Ico,Nat.add_sub_cancel_left] at ht ⊢
  apply le_trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg b))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scale hb)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h : 24 * (b:ℝ) ≤ 25 * p.m := by exact_mod_cast hm
  have hh : 24/25 * (b:ℝ) ≤ p.m := by linarith
  convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (by positivity : 0 ≤ (b:ℝ)^(484/1000:ℝ)) using 1 <;> ring

end
end DigitCover.Central

namespace DigitCover.Frame
noncomputable section
open Finset
open scoped ComplexConjugate
variable {β : Type}

def row (s : Stage ℕ β) (f : ℕ → ℂ) (k : β) :=
  ∑ y ∈ s.inputs, f y * s.coef y k
def adj (s : Stage ℕ β) (H : β → ℂ) (y : ℕ) :=
  ∑ k ∈ s.outputs, H k * conj (s.coef y k)

def full (s : Stage ℕ β) :=
  ∀ f : ℕ → ℂ, (∀ k ∈ s.outputs, row s f k = 0) → ∀ y ∈ s.inputs, f y = 0

theorem dual (s : Stage ℕ β) (f : ℕ → ℂ) (H : β → ℂ) :
    ∑ k ∈ s.outputs, H k * conj (row s f k) =
      ∑ y ∈ s.inputs, adj s H y * conj (f y) := by
  simp only [row,adj,map_sum,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro k _
  ring

theorem dual_zero (s : Stage ℕ β) (f : ℕ → ℂ)
    (hf : ∀ y ∈ s.inputs, adj s (row s f) y = 0) :
    ∀ k ∈ s.outputs, row s f k = 0 := by
  have he : ∑ k ∈ s.outputs, ‖row s f k‖^2 = 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',dual,Complex.ofReal_zero]
    exact sum_eq_zero fun y hy => by rw [hf y hy,zero_mul]
  intro k hk
  have hh := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he k hk
  simpa using hh

def fill (S : Finset ℕ) (f : S → ℂ) (y : ℕ) :=
  if hy : y ∈ S then f ⟨y,hy⟩ else 0

theorem fill_at {S : Finset ℕ} (f : S → ℂ) (y : S) : fill S f y = f y := by
  simp [fill,y.property]

def operator (s : Stage ℕ β) : (s.inputs → ℂ) →ₗ[ℂ] (s.inputs → ℂ) where
  toFun f y := adj s (row s (fill s.inputs f)) y
  map_add' f g := by
    have he (x : ℕ) : fill s.inputs (f+g) x = fill s.inputs f x + fill s.inputs g x := by
      unfold fill
      split <;> simp
    funext y
    simp only [adj,row,he,add_mul,sum_add_distrib,Pi.add_apply]
  map_smul' c f := by
    have he (x : ℕ) : fill s.inputs (c • f) x = c * fill s.inputs f x := by
      unfold fill
      split <;> simp
    funext y
    simp only [adj,row,he,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,sum_mul,mul_assoc]

theorem solve (s : Stage ℕ β) (hs : full s) (v : ℕ → ℂ) :
    ∃ f : ℕ → ℂ, ∀ y ∈ s.inputs, adj s (row s f) y = v y := by
  have hi : Function.Injective (operator s) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have h₀ (y : ℕ) (hy : y ∈ s.inputs) :
        adj s (row s (fill s.inputs f)) y = 0 := congrFun hf ⟨y,hy⟩
    funext y
    exact (fill_at f y).symm.trans (hs _ (dual_zero s _ h₀) y y.property)
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective hi (fun y => v y)
  exact ⟨fill s.inputs f,fun y hy => congrFun hf ⟨y,hy⟩⟩

end
end DigitCover.Frame

namespace DigitCover.Path
noncomputable section
open Finset
variable {l i : ℕ}

def d (l i : ℕ) := (i:ℝ) * (l - (i:ℝ)) / l

theorem d_zero (l : ℕ) : d l 0 = 0 := by simp [d]
theorem d_end (l : ℕ) : d l l = 0 := by simp [d]
theorem d_nn (hi : i ≤ l) : 0 ≤ d l i := by
  have h : 0 ≤ (l:ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  unfold d
  positivity

theorem d_pos (hi : 0 < i) (hl : i < l) : 0 < d l i := by
  have h : 0 < (l:ℝ) - i := sub_pos.mpr (by exact_mod_cast hl)
  have he : 0 < l := by omega
  unfold d
  positivity

theorem d_step (hi : i < l) : |d l (i+1) - d l i| ≤ 1 := by
  have hl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have he : (i:ℝ) + 1 ≤ l := by exact_mod_cast hi
  rw [d,d,← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl,abs_le]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

def flux (l : ℕ) (g : ℕ → ℂ) (i : ℕ) := (d l i:ℂ) * g i
def delta (v : ℕ → ℂ) (i : ℕ) := v (i+1) - v i
def heat (l : ℕ) (g : ℕ → ℂ) (i : ℕ) := d l i * ‖g i‖^2

theorem point_real {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : |b-a| ≤ 1) :
    201/16 * |b*v^2 - a*u^2| ≤ (b*v-a*u)^2 + 428/5*(v^2+u^2) := by
  have hh : |b*v^2 - a*u^2| ≤ |b*v-a*u| * (v+u) + v*u := by
    rw [show b*v^2-a*u^2 = (b*v-a*u)*(v+u) - (b-a)*(v*u) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (add_nonneg hv hu),abs_of_nonneg (mul_nonneg hv hu)]
    apply add_le_add_right
    exact mul_le_of_le_one_left (by positivity) he
  have hc := sq_nonneg (|b*v-a*u| - 201/32*(v+u))
  have hb := sq_abs (b*v-a*u)
  linarith only [hc,hb,hh,sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]

theorem point_step (hi : i < l) (g : ℕ → ℂ) :
    201/16 * |heat l g (i+1) - heat l g i| ≤
    ‖delta (flux l g) i‖^2 + 428/5*(‖g (i+1)‖^2+‖g i‖^2) := by
  apply le_trans (point_real (norm_nonneg (g i)) (norm_nonneg (g (i+1))) (d_step hi))
  apply add_le_add_left
  have hh := abs_norm_sub_norm_le (flux l g (i+1)) (flux l g i)
  have hf (j : ℕ) (hj : j ≤ l) : ‖flux l g j‖ = d l j * ‖g j‖ := by
    rw [flux,norm_mul,Complex.norm_real,Real.norm_of_nonneg (d_nn hj)]
  rw [hf _ hi,hf _ hi.le] at hh
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hh _

theorem path_variation (f : ℕ → ℝ) (hi : i ≤ l) (h₀ : f 0 = 0) (he : f l = 0) :
    2*f i ≤ ∑ j ∈ range l, |f (j+1) - f j| := by
  let v := fun j => |f (j+1) - f j|
  have h₁ : f i ≤ ∑ j ∈ range i, v j := by
    simpa only [sum_range_sub,h₀,sub_zero,v] using
      (sum_le_sum (s:=range i) fun j _ => le_abs_self (f (j+1)-f j))
  have h₂ : f i ≤ ∑ j ∈ Ico i l, v j := by
    apply le_trans _ (sum_le_sum (s:=Ico i l) fun j _ => neg_le_abs (f (j+1)-f j))
    rw [sum_neg_distrib,sum_Ico_sub _ hi,he]
    simp
  rw [two_mul]
  exact (add_le_add h₁ h₂).trans_eq (sum_range_add_sum_Ico v hi)

theorem trace_bound (hi : i ≤ l) (g : ℕ → ℂ) (hg : g l = 0) :
    201/8 * heat l g i ≤
      (∑ j ∈ range l, ‖delta (flux l g) j‖^2) + 856/5 * ∑ j ∈ range l, ‖g j‖^2 := by
  have h₁ := path_variation (heat l g) hi (by simp [heat,d_zero]) (by simp [heat,d_end])
  have h₂ := sum_le_sum (s:=range l) fun j hj => point_step (mem_range.mp hj) g
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib] at h₂
  have h₃ : ∑ j ∈ range l, ‖g (j+1)‖^2 ≤ ∑ j ∈ range l, ‖g j‖^2 := by
    have he := (sum_range_succ' (fun j => ‖g j‖^2) l).symm.trans
      (sum_range_succ (fun j => ‖g j‖^2) l)
    rw [hg,norm_zero] at he
    linarith only [he,sq_nonneg ‖g 0‖]
  linarith only [h₁,h₂,h₃]

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
variable {l i t u : ℕ}

def vEnergy (l : ℕ) (g : ℕ → ℂ) :=
  (∑ j ∈ range l, ‖delta (flux l g) j‖^2) + 856/5 * ∑ j ∈ range l, ‖g j‖^2

def cell (S : Finset ℕ) (f : ℕ → ℂ) :=
  ‖∑ j ∈ S, f j‖^2 / (S.card:ℝ)

def cut (l t u : ℕ) (f : ℕ → ℂ) :=
  cell (range t) f + cell (Ico u l) f

theorem flux_start (l : ℕ) (g : ℕ → ℂ) : flux l g 0 = 0 := by simp [flux,d_zero]
theorem flux_end (l : ℕ) (g : ℕ → ℂ) : flux l g l = 0 := by simp [flux,d_end]

theorem vEnergy_nn (l : ℕ) (g : ℕ → ℂ) : 0 ≤ vEnergy l g := by
  unfold vEnergy
  positivity

theorem flux_sq (_hi : i ≤ l) (g : ℕ → ℂ) :
    ‖flux l g i‖^2 = heat l g i * d l i := by
  rw [flux,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,heat]
  ring

theorem flux_cell (l : ℕ) (hi : i ≤ l) (g : ℕ → ℂ) (hg : g l = 0)
    (S : Finset ℕ) (h : ℝ) (hp : 0 ≤ h)
    (hs : ‖∑ j ∈ S, delta (flux l g) j‖^2 = ‖flux l g i‖^2)
    (hc : d l i = S.card * h) :
    201/8 * cell S (delta (flux l g)) ≤ vEnergy l g * h := by
  rw [cell,hs,flux_sq hi,hc]
  rcases eq_or_ne S.card 0 with he|he
  · rw [he,Nat.cast_zero,div_zero,mul_zero]
    exact mul_nonneg (vEnergy_nn l g) hp
  have ht := mul_le_mul_of_nonneg_right (trace_bound hi g hg) hp
  apply le_trans _ ht
  have hu : (S.card:ℝ) ≠ 0 := by exact_mod_cast he
  field_simp
  exact le_rfl

theorem cut_delta (hl : 0 < l) (ht : t ≤ l) (hu : u ≤ l) (hgap : 20*u ≤ 20*t+l)
    (g : ℕ → ℂ) (hg : g l = 0) :
    4489/749 * cut l t u (delta (flux l g)) ≤ 134/535 * vEnergy l g := by
  have hp : 0 < (l:ℝ) := by positivity
  have hl' : (t:ℝ) ≤ l := by exact_mod_cast ht
  have h₁ := flux_cell l ht g hg (range t) (((l:ℝ)-t)/l)
    (div_nonneg (sub_nonneg.mpr hl') hp.le)
    (by simp only [delta,sum_range_sub,flux_start,sub_zero]) (by rw [d,card_range,mul_div_assoc])
  have h₂ := flux_cell l hu g hg (Ico u l) ((u:ℝ)/l) (by positivity)
    (by simp only [delta,sum_Ico_sub _ hu,flux_end,zero_sub,norm_neg])
    (by rw [Nat.card_Ico,Nat.cast_sub hu,d]; ring)
  have h₃ : ((l:ℝ)-t)/l + u/l ≤ 21/20 := by
    rw [← add_div,div_le_iff₀ hp]
    linarith only [show 20*(u:ℝ) ≤ 20*t+l by exact_mod_cast hgap]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (vEnergy_nn l g)
  rw [cut]
  linarith only [h₁,h₂,h₄]

theorem cell_cs (S : Finset ℕ) (f : ℕ → ℂ) :
    cell S f ≤ ∑ j ∈ S, ‖f j‖^2 := by
  rcases eq_or_ne S.card 0 with he|he
  · rw [cell,he,Nat.cast_zero,div_zero]
    positivity
  have hh : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  rw [cell,div_le_iff₀ hh,mul_comm]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)

theorem cut_cs (ht : t ≤ u) (hu : u ≤ l) (f : ℕ → ℂ) :
    cut l t u f ≤ ∑ j ∈ range l, ‖f j‖^2 := by
  apply (add_le_add (cell_cs _ _) (cell_cs _ _)).trans
  rw [← sum_range_add_sum_Ico (fun j => ‖f j‖^2) hu]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (range_mono ht) (by intros; positivity)) _

end
end DigitCover.Path

namespace DigitCover.Frame
noncomputable section
open Finset
open scoped ComplexConjugate
variable {β : Type} {s : Stage ℕ β} {p : Site} {d : ℕ} {Z : Finset Key}

def controls (s : Stage ℕ β) (p : Site) (d : ℕ) (Z : Finset Key) :=
  ∀ f : ℕ → ℂ, (∑ z ∈ Z, Path.cell (p.pieces d z) f) ≤
    ∑ k ∈ s.outputs, ‖row s f k‖^2
def signal (p : Site) (d : ℕ) (z : Key) (y : ℕ) : ℂ := if y ∈ p.pieces d z then 1 else 0
def Exact (s : Stage ℕ β) (p : Site) (d : ℕ) (B : Key → ℕ → ℂ) :=
  ∀ z, ∀ y ∈ s.inputs, adj s (row s (B z)) y = signal p d z y

theorem make_exact (s : Stage ℕ β) (hs : full s) (p : Site) (d : ℕ) :
    ∃ B, Exact s p d B := by
  choose B h using fun z => solve s hs (signal p d z)
  exact ⟨B,h⟩

theorem recover {B : Key → ℕ → ℂ} (he : Exact s p d B)
    (z : Key) (y : ℕ) (hy : y ∈ s.inputs) :
    ∑ k ∈ s.outputs, conj (row s (B z) k) * s.coef y k = signal p d z y := by
  have hh := congrArg (starRingEnd ℂ) (he z y hy)
  simpa only [adj,map_sum,map_mul,starRingEnd_self_apply,signal,apply_ite (starRingEnd ℂ),
    map_zero,map_one] using hh

def combine (Z : Finset Key) (A : Key → ℂ) (B : Key → ℕ → ℂ) (y : ℕ) :=
  ∑ z ∈ Z, A z * B z y

theorem combine_row (s : Stage ℕ β) (Z : Finset Key) (A : Key → ℂ)
    (B : Key → ℕ → ℂ) (k : β) :
    row s (combine Z A B) k = ∑ z ∈ Z, A z * row s (B z) k := by
  simp only [combine,row,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem evaluation {B : Key → ℕ → ℂ} (he : Exact s p d B) (hr : s.inputs = p.right)
    (Z : Finset Key) (A : Key → ℂ) (f : ℕ → ℂ) :
    ∑ k ∈ s.outputs, row s (combine Z A B) k * conj (row s f k) =
      ∑ z ∈ Z, A z * conj (∑ y ∈ p.pieces d z, f y) := by
  simp only [combine_row,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum,dual]
  congr 1
  have hh : ∑ y ∈ s.inputs, adj s (row s (B z)) y * conj (f y) =
      ∑ y ∈ s.inputs, signal p d z y * conj (f y) :=
    sum_congr rfl fun y hy => by rw [he _ _ hy]
  rw [hh,hr,map_sum]
  simp only [signal,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (show p.pieces d z ⊆ p.right from filter_subset _ _)]

theorem cell_pair (S : Finset ℕ) (f : ℕ → ℂ) (a : ℂ) :
    2*(a * conj (∑ y ∈ S, f y)).re ≤ S.card * ‖a‖^2 + Path.cell S f := by
  rcases eq_or_ne S.card 0 with hh|hh
  · simp [Path.cell,card_eq_zero.mp hh]
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
  rw [norm_mul,RCLike.norm_conj,Path.cell,← sub_le_iff_le_add',le_div_iff₀ hp]
  nlinarith only [sq_nonneg ((S.card:ℝ)*‖a‖ - ‖∑ y ∈ S, f y‖)]

theorem contraction {B : Key → ℕ → ℂ} (he : Exact s p d B) (hr : s.inputs = p.right)
    (hc : controls s p d Z) (A : Key → ℂ) :
    (∑ k ∈ s.outputs, ‖∑ z ∈ Z, A z * conj (row s (B z) k)‖^2) ≤
      ∑ z ∈ Z, (p.pieces d z).card * ‖A z‖^2 := by
  let a := fun z => conj (A z)
  let f := combine Z a B
  have hh : (↑(∑ k ∈ s.outputs, ‖row s f k‖^2):ℂ) =
      ∑ z ∈ Z, a z * conj (∑ y ∈ p.pieces d z, f y) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    exact evaluation he hr Z a f
  have hr' := congrArg Complex.re hh
  rw [Complex.ofReal_re,Complex.re_sum] at hr'
  have hp := sum_le_sum (s:=Z) (fun z _ => cell_pair (p.pieces d z) f (a z))
  rw [← mul_sum,sum_add_distrib,← hr'] at hp
  have ha (z : Key) : ‖a z‖ = ‖A z‖ := RCLike.norm_conj _
  simp only [ha] at hp
  have hv (k : β) : ∑ z ∈ Z, A z * conj (row s (B z) k) = conj (row s f k) := by
    simp [f,a,combine_row]
  simp only [hv,RCLike.norm_conj]
  linarith only [hc f,hp]

end
end DigitCover.Frame

namespace DigitCover.Frame
noncomputable section
open Finset
open scoped ComplexConjugate
variable {β : Type} {b d : ℕ} {s : Stage ℕ β} {p : Site} {z : Key}

def code (b : ℕ) (z : Key) := if z.1 < 0 then (z.1+b).toNat else z.1.toNat
def group (p : Site) (b d i : ℕ) := (p.labels d).filter (fun z => code b z = i)

theorem coded (hp : p.Good b) (hn : p.pin ≠ true) (hz : z ∈ p.labels d) :
    code b z ∈ range b ∧
    (if z.1 < 0 then z.1 + b else z.1) = (code b z:ℤ) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := labelled hz
  have hh := p.left_lt b hp hx
  have hi := p.right_lt b hp hy
  simp only [code,Site.lab,ite_eq_right hn,mem_range]
  split <;> omega

theorem tone_code (hb : 0 < b) (hp : p.Good b) (hn : p.pin ≠ true)
    (hz : z ∈ p.labels d) (i : ℕ) :
    tone b i (p.diff z) = tone b i (code b z) := by
  rw [Site.diff,ite_eq_right hn,← (coded hp hn hz).2]
  split
  · unfold tone
    rw [show -((i:ℝ) * ↑(z.1+(b:ℤ)) / b) = -((i:ℝ)*z.1/b) + ↑(-(i:ℤ)) by
      push_cast; field_simp; ring,e_add',(dft_unit _).mpr ⟨_,rfl⟩,mul_one]
  rfl

theorem orthogonal (hb : 0 < b) (hp : p.Good b) (hn : p.pin ≠ true) (d : ℕ)
    (A : Key → ℂ) :
    ∑ i ∈ range b, ‖∑ z ∈ p.labels d, A z * tone b i (p.diff z)‖^2 =
      b * ∑ j ∈ range b, ‖∑ z ∈ group p b d j, A z‖^2 := by
  let D := fun j => ∑ z ∈ group p b d j, A z
  apply Eq.trans _ (transform_sq hb (range b) id D (fun _ hj => mem_range.mp hj)
    (fun _ _ _ _ he => he))
  apply sum_congr rfl
  intro i _
  have hh : ∑ z ∈ p.labels d, A z * tone b i (p.diff z) = transform b (range b) id D i := by
    rw [← sum_fiberwise_of_maps_to (fun z hz => (coded hp hn hz).1)]
    apply sum_congr rfl
    intro j _
    rw [show D j = ∑ z ∈ group p b d j, A z from rfl,sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [tone_code hb hp hn (mem_filter.mp hz).1,(mem_filter.mp hz).2]
    simp [tone]
  rw [hh]

def build (s : Stage ℕ β) (B : Key → ℕ → ℂ) : Channel β :=
  ⟨s.outputs,fun z k => conj (row s (B z) k),s.coef,s.fee⟩

theorem key_single (hb : 0 < b) (hp : p.Good b) (hn : p.pin ≠ true)
    (hr : s.inputs = p.right) {B : Key → ℕ → ℂ} (he : Exact s p d B)
    (hc : ∀ j ∈ range b, controls s p d (group p b d j)) (A : Key → ℂ) :
    (∑ i ∈ range b, ∑ k ∈ s.outputs,
      ‖∑ z ∈ p.labels d, A z * (tone b i (p.diff z) * (build s B).a z k)‖^2) ≤
    ∑ z ∈ p.labels d, b * ((p.pieces d z).card:ℝ) * ‖A z‖^2 := by
  rw [sum_comm]
  have hh (k : β) :
      (∑ i ∈ range b, ‖∑ z ∈ p.labels d, A z * (tone b i (p.diff z) * (build s B).a z k)‖^2) =
      b * ∑ j ∈ range b, ‖∑ z ∈ group p b d j, A z * conj (row s (B z) k)‖^2 := by
    simpa only [build,mul_assoc,mul_comm (tone b _ _) (conj _)] using
      orthogonal hb hp hn d (fun z => A z * conj (row s (B z) k))
  simp_rw [hh,← mul_sum,mul_assoc (b:ℝ)]
  rw [sum_comm,← mul_sum,← sum_fiberwise_of_maps_to (fun z hz => (coded hp hn hz).1)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => contraction he hr (hc j hj) A)
    (Nat.cast_nonneg b)

theorem key_sound (hb : 0 < b) (hp : p.Good b) (hn : p.pin ≠ true)
    (hr : s.inputs = p.right) {B : Key → ℕ → ℂ} (he : Exact s p d B)
    (hc : ∀ j ∈ range b, controls s p d (group p b d j)) :
    sound b 1 ((build s B).keyStage p b d) := by
  constructor
  · intro z _
    simp only [Channel.keyStage]
    positivity
  intro ι I F
  simp only [pow_one,Channel.keyStage,build,mul_sum]
  have h := sum_le_sum (s:=I) fun u _ => key_single hb hp hn hr he hc (fun z => F z u)
  rw [sum_comm, sum_comm (s:=I) (t:=p.labels d)] at h
  simp_rw [sum_comm (s:=s.outputs) (t:=I)]
  exact h

end
end DigitCover.Frame

namespace DigitCover
noncomputable section
open Finset
open scoped ComplexConjugate
variable {α β ι : Type} {b q : ℕ}

def gram (I : Finset ι) (F : α → ι → ℂ) (r : α × α) :=
  ∑ u ∈ I, F r.1 u * conj (F r.2 u)

def rowMass (I : Finset ι) (F : α → ι → ℂ) (x : α) :=
  ∑ u ∈ I, ‖F x u‖^2

def quad (b : ℕ) (s : Stage α β) (I : Finset ι) (F : α → ι → ℂ) (i : ℕ) :=
  ∑ k ∈ s.outputs, ∑ u ∈ I,
    ‖∑ x ∈ s.inputs, F x u * (tone b i (s.charge x) * s.coef x k)‖^2

def phase (b i : ℕ) (c : α → ℤ) (r : α × α) :=
  tone b i (c r.1) * conj (tone b i (c r.2))

theorem quad_eq (b : ℕ) (s : Stage α β) (I : Finset ι) (F : α → ι → ℂ) (i : ℕ) :
    (quad b s I F i : ℂ) =
      ∑ r ∈ s.inputs ×ˢ s.inputs,
        gram s.outputs s.coef r * phase b i s.charge r * gram I F r := by
  simp only [quad,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',
    map_sum,map_mul,sum_mul,mul_sum]
  calc
    _ = ∑ k ∈ s.outputs, ∑ u ∈ I, ∑ r ∈ s.inputs ×ˢ s.inputs,
        (s.coef r.1 k * conj (s.coef r.2 k)) * phase b i s.charge r *
          (F r.1 u * conj (F r.2 u)) := by
      simp only [sum_product,phase]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [gram,sum_mul,mul_sum]
      rw [sum_comm, sum_comm (s:=s.inputs ×ˢ s.inputs)]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]

theorem gram_le (I : Finset ι) (F : α → ι → ℂ) (r : α × α) :
    ‖gram I F r‖^2 ≤ rowMass I F r.1 * rowMass I F r.2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp only [norm_mul,RCLike.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem phase_eq (b i : ℕ) (c : α → ℤ) (r : α × α) :
    phase b i c r = tone b i (c r.1-c r.2) := by
  unfold phase tone
  rw [e_conj', ← e_add']
  congr 1
  push_cast
  ring

theorem tone_product (b i : ℕ) (v : Fin q → ℤ) :
    ∏ j, tone b i (v j) = tone b i (∑ j, v j) := by
  suffices ∀ S : Finset (Fin q), ∏ j ∈ S, tone b i (v j) = tone b i (∑ j ∈ S, v j) from
    this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [tone,e]
  | insert j S hn ih =>
    rw [prod_insert hn,sum_insert hn,ih]
    unfold tone
    rw [← e_add']
    congr 1
    push_cast
    ring

theorem tone_total (hb : 0 < b) (z : ℤ) :
    ∑ i ∈ range b, tone b i z =
      if e (-(z:ℝ)/b) = 1 then (b:ℂ) else 0 := by
  let u := e (-(z:ℝ)/b)
  have hu (i : ℕ) : tone b i z = u ^ i := by
    unfold u tone e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hu]
  split
  · rename_i he
    change u = 1 at he
    simp [he]
  rename_i he
  have h : u^b = 1 := by
    rw [← hu, tone, mul_div_cancel_left₀ _ (by positivity : (b:ℝ) ≠ 0)]
    exact (dft_unit _).mpr ⟨-z,by push_cast; rfl⟩
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
  rw [geom_sum_mul,h,sub_self]

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
open scoped ComplexConjugate
variable {α β ι : Type} {b q : ℕ}

def positiveGram (s : Stage α β) :=
  ∀ r ∈ s.inputs ×ˢ s.inputs, gram s.outputs s.coef r = (‖gram s.outputs s.coef r‖:ℂ)

def trials (s : Stage α β) (q : ℕ) :=
  Fintype.piFinset (fun _ : Fin q => s.inputs ×ˢ s.inputs)

def multCharge (c : α → ℤ) (r : Fin q → α × α) :=
  ∑ j, (c (r j).1 - c (r j).2)

def weight (b : ℕ) (s : Stage α β) (r : Fin q → α × α) : ℝ :=
  (∏ j, ‖gram s.outputs s.coef (r j)‖) *
    (if e (-(multCharge s.charge r:ℝ)/b) = 1 then (b:ℝ) else 0)

theorem weight_nonneg (b : ℕ) (s : Stage α β) (r : Fin q → α × α) :
    0 ≤ weight b s r := by
  unfold weight
  split <;> positivity

theorem moment_expand (s : Stage α β) (b q : ℕ) (I : Finset ι) (F : α → ι → ℂ) (i : ℕ) :
    (quad b s I F i : ℂ)^q =
      ∑ r ∈ trials s q, (∏ j, gram s.outputs s.coef (r j)) *
        tone b i (multCharge s.charge r) * ∏ j, gram I F (r j) := by
  rw [quad_eq]
  let f := fun r => gram s.outputs s.coef r * phase b i s.charge r * gram I F r
  have hh : (∑ r ∈ s.inputs ×ˢ s.inputs, f r)^q =
      ∏ _j : Fin q, ∑ r ∈ s.inputs ×ˢ s.inputs, f r := by simp
  rw [hh, prod_univ_sum (fun _ : Fin q => s.inputs ×ˢ s.inputs) (fun _ r => f r)]
  apply sum_congr rfl
  intro r _
  simp only [f,prod_mul_distrib,phase_eq,tone_product,multCharge]

theorem moment_eq (hb : 0 < b) (s : Stage α β) (hs : positiveGram s)
    (q : ℕ) (I : Finset ι) (F : α → ι → ℂ) :
    (↑(∑ i ∈ range b, (quad b s I F i)^q) : ℂ) =
      ∑ r ∈ trials s q, (weight b s r:ℂ) * (∏ j, gram I F (r j)) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,moment_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← sum_mul, ← mul_sum,tone_total hb]
  have he (j : Fin q) := hs _ (Fintype.mem_piFinset.mp hr j)
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_prod,apply_ite Complex.ofReal,
    Complex.ofReal_natCast,Complex.ofReal_zero,← he]

def testPrice (b q : ℕ) (s : Stage α β) :=
  ∑ i ∈ range b, (∑ k ∈ s.outputs,
    ‖∑ x ∈ s.inputs, tone b i (s.charge x) * s.coef x k‖^2)^q

theorem weights_sum (hb : 0 < b) (s : Stage α β) (hs : positiveGram s) (q : ℕ) :
    ∑ r ∈ trials s q, weight b s r = testPrice b q s := by
  apply Complex.ofReal_injective
  symm
  simpa only [quad,testPrice,gram,map_one,one_mul,mul_one,sum_singleton,prod_const_one,
    Complex.ofReal_sum] using moment_eq hb s hs q ({()} : Finset Unit) (fun _ _ => 1)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
variable {α β ι : Type} {b q : ℕ}

theorem gram_pow (I : Finset ι) (F : α → ι → ℂ) (r : α × α) (q : ℕ) :
    ‖gram I F r‖^q ≤ (rowMass I F r.1 ^ q + rowMass I F r.2 ^ q) / 2 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (gram_le I F r) q
  rw [mul_pow,pow_right_comm] at h
  have hn (x : α) : 0 ≤ rowMass I F x := sum_nonneg fun _ _ => sq_nonneg _
  apply (pow_le_pow_iff_left₀ (by positivity) (by have := hn r.1; have := hn r.2; positivity)
    (by decide : 2 ≠ 0)).mp
  linarith only [h,sq_nonneg (rowMass I F r.1 ^ q - rowMass I F r.2 ^ q)]

theorem gram_prod (hq : 0 < q) (I : Finset ι) (F : α → ι → ℂ) (r : Fin q → α × α) :
    ∏ j, ‖gram I F (r j)‖ ≤
      ∑ j, (q:ℝ)⁻¹ * ((rowMass I F (r j).1 ^ q + rowMass I F (r j).2 ^ q) / 2) := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hg := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (q:ℝ)⁻¹)
    (fun j => ‖gram I F (r j)‖^q) (by intros; positivity)
      (by simp [hq']) (by intros; positivity)
  have he (j : Fin q) :
      (‖gram I F (r j)‖^q)^((q:ℝ)⁻¹) = ‖gram I F (r j)‖ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _),mul_inv_cancel₀ hq',Real.rpow_one]
  simp only [he] at hg
  exact hg.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (gram_pow I F (r j) q)
    (by positivity))

open Classical in
def share (r : Fin q → α × α) (x : α) : ℝ :=
  ∑ j, (q:ℝ)⁻¹ * (((if (r j).1 = x then (1:ℝ) else 0) +
    (if (r j).2 = x then (1:ℝ) else 0)) / 2)

theorem share_nonneg (r : Fin q → α × α) (x : α) : 0 ≤ share r x := by
  unfold share
  apply sum_nonneg
  intro j _
  split <;> split <;> positivity

theorem share_apply (s : Stage α β) (r : Fin q → α × α)
    (hr : r ∈ trials s q) (D : α → ℝ) :
    ∑ x ∈ s.inputs, share r x * D x =
      ∑ j, (q:ℝ)⁻¹ * ((D (r j).1 + D (r j).2)/2) := by
  classical
  simp only [share,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  obtain ⟨h₁,h₂⟩ := mem_product.mp (Fintype.mem_piFinset.mp hr j)
  simp only [mul_assoc, div_mul_eq_mul_div, add_mul, ite_mul,one_mul,zero_mul,← mul_sum,
    ← sum_div,sum_add_distrib,sum_ite_eq,ite_eq_left h₁,ite_eq_left h₂]

def allocation (b q : ℕ) (s : Stage α β) (x : α) :=
  ∑ r ∈ trials s q, weight b s r * share r x

theorem allocation_nonneg (b q : ℕ) (s : Stage α β) (x : α) : 0 ≤ allocation b q s x :=
  sum_nonneg fun r _ => mul_nonneg (weight_nonneg b s r) (share_nonneg r x)

theorem allocation_apply (b q : ℕ) (s : Stage α β) (D : α → ℝ) :
    ∑ x ∈ s.inputs, allocation b q s x * D x =
      ∑ r ∈ trials s q, weight b s r * ∑ j, (q:ℝ)⁻¹ * ((D (r j).1 + D (r j).2)/2) := by
  simp only [allocation,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← mul_sum,share_apply _ r hr D]

theorem allocation_total (hb : 0 < b) (hq : 0 < q)
    (s : Stage α β) (hs : positiveGram s) :
    ∑ x ∈ s.inputs, allocation b q s x = testPrice b q s := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  simpa [show (1+1:ℝ)/2=1 by norm_num,hq',weights_sum hb s hs] using
    allocation_apply b q s (fun _ => 1)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
variable {α β ι : Type} {b q d : ℕ} {p : Site}

theorem moment_bound (hb : 0 < b) (hq : 0 < q) (s : Stage α β)
    (hs : positiveGram s) (I : Finset ι) (F : α → ι → ℂ) :
    ∑ i ∈ range b, (quad b s I F i)^q ≤
    ∑ x ∈ s.inputs, allocation b q s x * (rowMass I F x)^q := by
  have hh : 0 ≤ ∑ i ∈ range b, (quad b s I F i)^q := by unfold quad; positivity
  rw [allocation_apply b q s (fun x => rowMass I F x ^ q),← Real.norm_of_nonneg hh,
    ← Complex.norm_real,moment_eq hb s hs]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg ..),norm_prod]
  exact mul_le_mul_of_nonneg_left (gram_prod hq I F r) (weight_nonneg ..)

theorem allocation_sound (hb : 0 < b) (hq : 0 < q) (s : Stage α β)
    (hs : positiveGram s) : sound b q {s with fee := allocation b q s} :=
  ⟨fun x _ => allocation_nonneg _ _ _ x,fun _ I F => moment_bound hb hq s hs I F⟩

def sampled (c : Channel β) (p : Site) (b q : ℕ) :=
  {c with μ := allocation b q (c.pointStage p)}

theorem sampled_ready (hb : 0 < b) (hq : 0 < q) (c : Channel β)
    (hs : positiveGram (c.pointStage p))
    (he : ∀ z ∈ p.labels d, ∀ y ∈ p.right, (∑ k ∈ c.slots, c.a z k * c.g y k) =
      if y ∈ p.pieces d z then 1 else 0)
    (hk : sound b 1 (c.keyStage p b d)) :
    (sampled c p b q).Admissible p b d q :=
  ⟨he,hk,allocation_sound hb hq (c.pointStage p) hs⟩

theorem sampled_tariff (hb : 0 < b) (hq : 0 < q) (c : Channel β)
    (hs : positiveGram (c.pointStage p)) (hn : p.pin ≠ true)
    (hcost : (b:ℝ)^q * testPrice b q (c.pointStage p) ≤
      ((p.left.card:ℝ) * p.right.card)^q * (b:ℝ)^(484/1000:ℝ)) :
    tariff b q (sampled c p b q) p := by
  have hx : expense (sampled c p b q) p = testPrice b q (c.pointStage p) :=
    allocation_total hb hq _ hs
  rw [tariff,hx,ite_eq_right hn,mul_one]
  exact hcost

theorem positive_of_nonneg (s : Stage α β)
    (hn : ∀ x ∈ s.inputs, ∀ k ∈ s.outputs, s.coef x k = (‖s.coef x k‖:ℂ)) : positiveGram s := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  let D := ∑ k ∈ s.outputs, ‖s.coef r.1 k‖ * ‖s.coef r.2 k‖
  have hD : 0 ≤ D := by unfold D; positivity
  have eq : gram s.outputs s.coef r = (D:ℂ) := by
    rw [gram,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k hk
    rw [Complex.ofReal_mul,← hn _ h₁ k hk]
    rw [show starRingEnd ℂ (s.coef r.2 k) = (‖s.coef r.2 k‖:ℂ) from
      (congrArg (starRingEnd ℂ) (hn _ h₂ k hk)).trans (Complex.conj_ofReal _)]
  rw [eq,Complex.norm_real,Real.norm_of_nonneg hD]

end
end DigitCover

namespace DigitCover.Frame
noncomputable section
open Finset
variable {β : Type} {b d q : ℕ} {s : Stage ℕ β} {p : Site}

theorem admissible (hb : 0 < b) (hq : 0 < q) (hp : p.Good b) (hn : p.pin ≠ true)
    (hr : s.inputs = p.right) (hu : s.charge = fun y : ℕ => (y:ℤ))
    (hs : full s) (hg : positiveGram s)
    (hc : ∀ j ∈ range b, controls s p d (group p b d j))
    (ht : (b:ℝ)^q * testPrice b q s ≤ ((p.left.card:ℝ)*p.right.card)^q *
      (b:ℝ)^(484/1000:ℝ)) :
    ∃ c : Channel β, c.Admissible p b d q ∧ tariff b q c p := by
  obtain ⟨B,he⟩ := make_exact s hs p d
  have hh : (build s B).pointStage p = s := by
    simp only [Channel.pointStage,build,← hr,← hu]
  have hpg : positiveGram ((build s B).pointStage p) := hh.symm ▸ hg
  refine ⟨sampled (build s B) p b q, sampled_ready hb hq _ hpg ?_
    (key_sound hb hp hn hr he hc), sampled_tariff hb hq _ hpg hn (by rwa [hh])⟩
  intro z _ y hy
  exact recover he z y (by rwa [hr])

end
end DigitCover.Frame

namespace DigitCover.Path
noncomputable section
open Finset
variable {l t u : ℕ}

def adjust (f j : ℕ → ℂ) (i : ℕ) := f i - 67/107 * j i
def work (l : ℕ) (f g : ℕ → ℂ) :=
  (∑ i ∈ range l, ‖f i - delta (flux l g) i‖^2) + 64 * ∑ i ∈ range l, ‖g i‖^2
def price (l : ℕ) (f g : ℕ → ℂ) :=
  2/5 * (∑ i ∈ range l, ‖f i‖^2) + 67/100 * work l f g

theorem balance (z w : ℂ) :
    107/100 * ‖z - 67/107 * w‖^2 + 134/535 * ‖w‖^2 =
      2/5 * ‖z‖^2 + 67/100 * ‖z-w‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,div_eq_mul_inv]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  ring

theorem split_cost (z w : ℂ) :
    ‖z‖^2 ≤ 107/100 * ‖z-67/107*w‖^2 + 4489/749 * ‖w‖^2 := by
  have hh : ‖z‖ ≤ ‖z-67/107*w‖ + 67/107*‖w‖ := by
    have h := norm_add_le (z-67/107*w) (67/107*w)
    rw [sub_add_cancel,norm_mul] at h
    norm_num at h
    exact h
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  linarith only [sq_nonneg (7*‖z-67/107*w‖ - 6700/107 * ‖w‖)]

theorem cell_adjust (S : Finset ℕ) (f j : ℕ → ℂ) :
    cell S f ≤ 107/100 * cell S (adjust f j) + 4489/749 * cell S j := by
  simp only [cell,adjust,sum_sub_distrib,← mul_sum,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (split_cost _ _) (Nat.cast_nonneg _)

theorem cut_adjust (l t u : ℕ) (f j : ℕ → ℂ) :
    cut l t u f ≤ 107/100 * cut l t u (adjust f j) + 4489/749 * cut l t u j := by
  unfold cut
  linarith only [cell_adjust (range t) f j,cell_adjust (Ico u l) f j]

theorem pay (l : ℕ) (f g : ℕ → ℂ) :
    107/100 * (∑ i ∈ range l, ‖adjust f (delta (flux l g)) i‖^2) +
    134/535 * vEnergy l g = price l f g := by
  rw [vEnergy,price,work,mul_add,mul_add]
  simp only [← add_assoc]
  congr 1
  · rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => balance _ _
  ring

theorem cut_bound (hl : 0 < l) (ht : t ≤ u) (hu : u ≤ l) (hgap : 20*u ≤ 20*t+l)
    (f g : ℕ → ℂ) (hg : g l = 0) :
    cut l t u f ≤ price l f g := by
  rw [← pay]
  exact (cut_adjust _ _ _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (cut_cs ht hu _) (by norm_num))
    (cut_delta hl (ht.trans hu) hu hgap g hg))

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
variable {l i : ℕ}

def march (l : ℕ) (f : ℕ → ℝ) (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,0)
  | i+1 =>
    let s := march l f a i
    let v := s.2 + s.1 - f i
    (s.1 + 64 * v / d l (i+1)^2,v)

theorem march_snd (l : ℕ) (f : ℕ → ℝ) (a : ℝ) (i : ℕ) :
    (march l f a (i+1)).2 = (march l f a i).2 + (march l f a i).1 - f i := by
  rw [march]

theorem march_fst (l : ℕ) (f : ℕ → ℝ) (a : ℝ) (i : ℕ) :
    (march l f a (i+1)).1 =
      (march l f a i).1 + 64 * (march l f a (i+1)).2 / d l (i+1)^2 := by
  rw [march]

theorem march_lin (l : ℕ) (f : ℕ → ℝ) (a : ℝ) (i : ℕ) :
    (march l f a i).1 = (march l f 0 i).1 + a * (march l 0 1 i).1 ∧
    (march l f a i).2 = (march l f 0 i).2 + a * (march l 0 1 i).2 := by
  induction i with
  | zero => simp [march]
  | succ i ih =>
    simp only [march_fst,march_snd,ih.1,ih.2,Pi.zero_apply]
    constructor <;> ring

theorem march_hom (l i : ℕ) :
    1 ≤ (march l 0 1 i).1 ∧ (i:ℝ) ≤ (march l 0 1 i).2 := by
  induction i with
  | zero => simp [march]
  | succ i ih =>
    have hh : (↑(i+1:ℕ):ℝ) ≤ (march l 0 1 (i+1)).2 := by
      rw [march_snd,Pi.zero_apply,Nat.cast_add,Nat.cast_one]
      linarith only [ih.1,ih.2]
    refine ⟨?_,hh⟩
    rw [march_fst]
    have hn : 0 ≤ (march l 0 1 (i+1)).2 := (Nat.cast_nonneg _).trans hh
    exact ih.1.trans (le_add_of_nonneg_right (by positivity))

def current (l : ℕ) (u : ℕ → ℝ) (i : ℕ) := d l i ^ 2 * (u (i-1)-u i) / 64

theorem end_current (l : ℕ) (u : ℕ → ℝ) : current l u l = 0 := by simp [current,d_end]
theorem start_current (l : ℕ) (u : ℕ → ℝ) : current l u 0 = 0 := by simp [current,d_zero]

def solves (l : ℕ) (f u : ℕ → ℝ) :=
  ∀ i < l, u i + (current l u (i+1) - current l u i) = f i

theorem have_solution (hl : 0 < l) (f : ℕ → ℝ) : ∃ u, solves l f u := by
  have hh : 0 < (march l 0 1 l).2 :=
    lt_of_lt_of_le (by positivity : 0 < (l:ℝ)) (march_hom l l).2
  let a := -(march l f 0 l).2 / (march l 0 1 l).2
  let u := fun i => (march l f a i).1
  have hv (i : ℕ) (hi : i ≤ l) : current l u i = -(march l f a i).2 := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [end_current,(march_lin _ _ _ _).2]
      unfold a
      field_simp
      ring
    cases i with
    | zero => simp [start_current,march]
    | succ i =>
      have he := d_pos (by omega) hi
      unfold current u
      rw [Nat.add_sub_cancel,march_fst]
      field_simp
      ring
  refine ⟨u,fun i hi => ?_⟩
  rw [hv (i+1) hi,hv i hi.le,march_snd]
  unfold u
  ring

theorem solution_nonneg (u f : ℕ → ℝ) (hs : solves l f u) (hf : ∀ j < l, 0 ≤ f j)
    (hi : i < l) : 0 ≤ u i := by
  obtain ⟨j,hj,hm⟩ := exists_min_image (range l) u ⟨i,mem_range.mpr hi⟩
  have hj' := mem_range.mp hj
  apply le_trans _ (hm i (mem_range.mpr hi))
  have hn : 0 ≤ current l u j :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hm _ (mem_range.mpr (by omega)))))
      (by norm_num)
  have hm' : current l u (j+1) ≤ 0 := by
    rcases (Nat.succ_le_of_lt hj').eq_or_lt with he|he
    · rw [show j+1=l from he,end_current]
    rw [current,Nat.add_sub_cancel]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hm _ (mem_range.mpr he))))
      (by norm_num)
  linarith only [hs j hj',hf j hj', hn,hm']

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l : ℕ} {f u g : ℕ → ℂ}

structure Smooth (l : ℕ) (f u g : ℕ → ℂ) : Prop where
  main : ∀ i < l, u i + delta (flux l g) i = f i
  slope : ∀ i ≤ l, 64 * g i = d l i * (u (i-1)-u i)

theorem Smooth.end_zero (hs : Smooth l f u g) : g l = 0 := by
  have hh := hs.slope l le_rfl
  rw [d_end,Complex.ofReal_zero,zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem parts (hs : Smooth l f u g) (v : ℕ → ℂ) :
    ∑ i ∈ range l, u i * conj (delta (flux l v) i) =
      ∑ i ∈ range l, 64 * g i * conj (v i) := by
  let A := fun i => u (i-1) * conj (flux l v i)
  rw [← sub_eq_zero,← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range l, (A (i+1) - A i) := by
      apply sum_congr rfl
      intro i hi
      rw [hs.slope i (mem_range.mp hi).le]
      simp only [A,Nat.add_sub_cancel,delta,map_sub,flux,map_mul,Complex.conj_ofReal]
      ring
    _ = _ := by rw [sum_range_sub]; simp [A,flux_start,flux_end]

theorem cross (hs : Smooth l f u g) (v : ℕ → ℂ) (w : ℕ → ℂ) :
    (∑ i ∈ range l, u i * conj (w i)) + 64 * (∑ i ∈ range l, g i * conj (v i)) =
    ∑ i ∈ range l, u i * conj (w i + delta (flux l v) i) := by
  simp only [map_add,mul_add,sum_add_distrib,parts hs,mul_sum,mul_assoc]

theorem residual (hs : Smooth l f u g) :
    (∑ i ∈ range l, ‖u i‖^2) + 64 * ∑ i ∈ range l, ‖g i‖^2 = work l f g := by
  rw [work]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← hs.main i (mem_range.mp hi),add_sub_cancel_right]

theorem dual_value (hs : Smooth l f u g) :
    (work l f g:ℂ) = ∑ i ∈ range l, u i * conj (f i) := by
  rw [← residual hs]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_ofNat,← Complex.mul_conj']
  rw [cross hs]
  apply sum_congr rfl
  intro i hi
  rw [hs.main i (mem_range.mp hi)]

theorem cross_le (x y : ℂ) : 2 * (x * conj y).re ≤ ‖x‖^2 + ‖y‖^2 := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
  linarith only [sq_nonneg (x.re - y.re),sq_nonneg (x.im - y.im)]

theorem CS_sum (x y : ℕ → ℂ) (l : ℕ) :
    2 * (∑ i ∈ range l, x i * conj (y i)).re ≤
      (∑ i ∈ range l, ‖x i‖^2) + ∑ i ∈ range l, ‖y i‖^2 := by
  rw [Complex.re_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => cross_le _ _

theorem minimal (hs : Smooth l f u g) (v : ℕ → ℂ) : price l f g ≤ price l f v := by
  have he := cross hs v (fun i => f i - delta (flux l v) i)
  simp only [sub_add_cancel,← dual_value hs] at he
  have hr := congrArg Complex.re he
  have scale (c : ℂ) : (64*c).re = 64*c.re := by norm_num [Complex.mul_re]
  simp only [Complex.add_re,Complex.ofReal_re,scale] at hr
  have hw : work l f g ≤ work l f v := by
    have h₁ := CS_sum u (fun i => f i - delta (flux l v) i) l
    have h₂ := CS_sum g v l
    have h₃ := residual hs
    unfold work at *
    linarith only [h₁,h₂,h₃,hr]
  unfold price
  gcongr

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l : ℕ}

def spike (y i : ℕ) : ℝ := if y = i then 1 else 0

theorem solution_exists (l : ℕ) (f : ℕ → ℝ) : ∃ u, solves l f u := by
  rcases l.eq_zero_or_pos with rfl|hl
  · exact ⟨0,by simp [solves]⟩
  exact have_solution hl f

def base (l y : ℕ) := Classical.choose (solution_exists l (spike y))
def atom (y i : ℕ) := (spike y i:ℂ)
def amp (l y i : ℕ) := (base l y i:ℂ)
def dir (l y i : ℕ) := (d l i * (base l y (i-1)-base l y i)/64:ℝ)
def slope (l y i : ℕ) := (dir l y i:ℂ)

theorem base_solves (l y : ℕ) : solves l (spike y) (base l y) :=
  Classical.choose_spec (solution_exists l (spike y))

theorem base_nonneg (y : ℕ) {i : ℕ} (hi : i < l) : 0 ≤ base l y i :=
  solution_nonneg _ _ (base_solves l y) (fun _ _ => by unfold spike; split <;> norm_num) hi

theorem atom_smooth (l y : ℕ) : Smooth l (atom y) (amp l y) (slope l y) := by
  constructor
  · intro i hi
    have he (j : ℕ) : flux l (slope l y) j = (current l (base l y) j:ℂ) := by
      simp only [flux,slope,dir,current]
      push_cast
      ring
    rw [delta,he,he,amp,atom,← Complex.ofReal_sub,← Complex.ofReal_add,base_solves l y _ hi]
  intro i _
  simp only [slope,dir,amp]
  push_cast
  ring

def mix (l : ℕ) (f : ℕ → ℂ) (A : ℕ → ℕ → ℂ) (i : ℕ) :=
  ∑ y ∈ range l, f y * A y i

theorem mix_atom (f : ℕ → ℂ) {i : ℕ} (hi : i < l) : mix l f atom i = f i := by
  simp [mix,atom,spike,apply_ite Complex.ofReal,mul_ite,mem_range.mpr hi]

theorem mix_smooth (l : ℕ) (f : ℕ → ℂ) :
    Smooth l f (mix l f (amp l)) (mix l f (slope l)) := by
  constructor
  · intro i hi
    have he (j : ℕ) : flux l (mix l f (slope l)) j =
        ∑ y ∈ range l, f y * flux l (slope l y) j := by
      simp only [flux,mix,mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    rw [delta,he,he,← sum_sub_distrib,mix,← sum_add_distrib]
    apply Eq.trans _ (mix_atom f hi)
    apply sum_congr rfl
    intro y _
    rw [← mul_sub,← mul_add]
    exact congrArg (f y * ·) ((atom_smooth l y).main i hi)
  intro i hi
  simp only [mix,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm, (atom_smooth l y).slope i hi, ← mul_sub,mul_left_comm]

theorem cross_atom (l x : ℕ) {y : ℕ} (hy : y < l) :
    (∑ i ∈ range l, amp l x i * conj (amp l y i)) +
      64 * (∑ i ∈ range l, slope l x i * conj (slope l y i)) = amp l x y := by
  rw [cross (atom_smooth l x)]
  calc
    _ = ∑ i ∈ range l, amp l x i * conj (atom y i) := by
      apply sum_congr rfl
      intro i hi
      rw [(atom_smooth l y).main i (mem_range.mp hi)]
    _ = _ := by simp [atom,spike,apply_ite Complex.ofReal,mul_ite,mem_range.mpr hy]

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l : ℕ}

abbrev Slot := ℕ × ℕ
def slots (l : ℕ) := range 3 ×ˢ range l

def coef (l y : ℕ) (k : Slot) : ℂ :=
  if k.1 = 0 then (Real.sqrt (2/5):ℂ) * atom y k.2
  else if k.1 = 1 then (Real.sqrt (67/100):ℂ) * amp l y k.2
  else (Real.sqrt (64*(67/100)):ℂ) * slope l y k.2

theorem slot_sum {M : Type} [AddCommMonoid M] (l : ℕ) (A : Slot → M) :
    ∑ k ∈ slots l, A k = (∑ i ∈ range l, A (0,i)) + (∑ i ∈ range l, A (1,i)) +
      ∑ i ∈ range l, A (2,i) := by
  rw [slots,sum_product, sum_range_succ,sum_range_succ,sum_range_one]

theorem scalar_mix (f : ℕ → ℂ) (A : ℕ → ℕ → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i ∈ range l, ‖∑ y ∈ range l, f y * ((Real.sqrt a:ℂ) * A y i)‖^2) =
      a * ∑ i ∈ range l, ‖mix l f A i‖^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (f _) (Real.sqrt a:ℂ),← mul_sum]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt ha,mix]

def value (l : ℕ) (f : ℕ → ℂ) := ∑ k ∈ slots l, ‖∑ y ∈ range l, f y * coef l y k‖^2

theorem value_eq (l : ℕ) (f : ℕ → ℂ) :
    value l f = price l f (mix l f (slope l)) := by
  rw [value,slot_sum]
  simp only [coef,ite_true,zero_ne_one,one_ne_zero,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,
    ite_false]
  rw [scalar_mix f atom (by norm_num),scalar_mix f (amp l) (by norm_num),
    scalar_mix f (slope l) (by norm_num)]
  have ha : ∑ i ∈ range l, ‖mix l f atom i‖^2 = ∑ i ∈ range l, ‖f i‖^2 :=
    sum_congr rfl fun i hi => by rw [mix_atom f (mem_range.mp hi)]
  rw [ha,price,← residual (mix_smooth l f)]
  ring

theorem value_le (l : ℕ) (f g : ℕ → ℂ) : value l f ≤ price l f g := by
  rw [value_eq]
  exact minimal (mix_smooth l f) g

theorem cut_le (hl : 0 < l) {t u : ℕ} (ht : t ≤ u) (hu : u ≤ l)
    (hgap : 20*u ≤ 20*t+l) (f : ℕ → ℂ) :
    cut l t u f ≤ value l f := by
  rw [value_eq]
  exact cut_bound hl ht hu hgap _ _ (mix_smooth l f).end_zero

theorem scale_gram (A : ℕ → ℕ → ℂ) {a : ℝ} (ha : 0 ≤ a) (x y : ℕ) :
    (∑ i ∈ range l, (Real.sqrt a:ℂ) * A x i * conj ((Real.sqrt a:ℂ) * A y i)) =
      (a:ℂ) * ∑ i ∈ range l, A x i * conj (A y i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,← sq,Real.sq_sqrt ha]

theorem coef_gram (x : ℕ) {y : ℕ} (hy : y < l) :
    ∑ k ∈ slots l, coef l x k * conj (coef l y k) =
    (↑(2/5 * spike x y + 67/100 * base l x y):ℂ) := by
  rw [slot_sum]
  simp only [coef,ite_true,one_ne_zero,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_false]
  rw [scale_gram atom (by norm_num),scale_gram (amp l) (by norm_num),
    scale_gram (slope l) (by norm_num)]
  have he : ∑ i ∈ range l, atom x i * conj (atom y i) = atom x y := by
    simp [atom,spike,apply_ite Complex.ofReal,mul_ite,mem_range.mpr hy]
  rw [he]
  have hh := cross_atom l x hy
  push_cast
  unfold atom
  unfold amp at *
  linear_combination (67/100:ℂ) * hh

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
variable {l : ℕ}

theorem telescope (f v : ℕ → ℝ) (l : ℕ) (h : ∀ i, f i = v (i+1) - v i) :
    ∑ i ∈ range l, f i = v l - v 0 := by
  simp only [h,sum_range_sub]

theorem d_sum (l : ℕ) :
    ∑ i ∈ range l, d l i = ((l:ℝ)^3 - l)/(6*l) := by
  let v := fun n : ℕ => (n:ℝ)*(n-1)*(3*l-2*n+1)/(6*l)
  rw [telescope _ v l]
  · simp [v]
    ring
  intro i
  unfold v d
  push_cast
  ring

theorem d_sq_sum (l : ℕ) :
    ∑ i ∈ range l, d l i ^ 2 = ((l:ℝ)^5 - l)/(30*(l:ℝ)^2) := by
  let v := fun n : ℕ =>
    (n:ℝ)*(n-1)*(5*(2*n-1)*(l:ℝ)^2 - 15*n*(n-1)*l +
      (2*n-1)*(3*n^2-3*n-1))/(30*(l:ℝ)^2)
  rw [telescope _ v l]
  · simp [v]
    ring
  intro i
  unfold v d
  push_cast
  ring

theorem d_lower (hl : 50 ≤ l) :
    333/2000 * (l:ℝ)^2 ≤ ∑ i ∈ range l, d l i := by
  have hp : 50 ≤ (l:ℝ) := by exact_mod_cast hl
  have ht : 0 < (l:ℝ) := by linarith
  rw [d_sum,le_div_iff₀ (by positivity)]
  have hh : 1000 ≤ (l:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hh ht.le]

theorem d_upper (hl : 0 < l) :
    ∑ i ∈ range l, d l i ^ 2 ≤ (l:ℝ)^3 / 30 := by
  rw [d_sq_sum,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α:=ℝ) l]

theorem d_next (hl : 0 < l) :
    ∑ i ∈ range l, d l i * d l (i+1) ≤ (l:ℝ)^3 / 30 := by
  have he : ∑ i ∈ range l, d l (i+1)^2 = ∑ i ∈ range l, d l i^2 := by
    have hh := (sum_range_succ' (fun i => d l i ^ 2) l).symm.trans
      (sum_range_succ (fun i => d l i ^ 2) l)
    simpa [d_zero,d_end] using hh
  have hh := sum_le_sum (s:=range l) (fun i _ =>
    show 2*(d l i*d l (i+1)) ≤ d l i ^2 + d l (i+1)^2 by nlinarith [sq_nonneg (d l i-d l (i+1))])
  rw [sum_add_distrib,he,← mul_sum] at hh
  linarith only [hh,d_upper hl]

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
open scoped ComplexConjugate
variable {l : ℕ} {f : ℕ → ℂ} {z : ℂ}

def slopeMag (z : ℂ) := ‖1-z‖^2
def omegaStep (z : ℂ) (x y : ℝ) := (y:ℂ)*(1-z)+(x:ℂ)*(1-conj z)

theorem real_slope (hz : ‖z‖ = 1) : slopeMag z = 2*(1-z.re) := by
  have hh : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  rw [slopeMag,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linarith only [hh]

theorem real_step (hz : ‖z‖ = 1) (x y : ℝ) :
    2*(omegaStep z x y).re = slopeMag z * (y+x) := by
  rw [real_slope hz]
  simp [omegaStep,Complex.mul_re]
  ring

theorem step_sq (hz : ‖z‖ = 1) (x y : ℝ) :
    ‖omegaStep z x y‖^2 = slopeMag z * ((y-x)^2+slopeMag z*(x*y)) := by
  have hh : z.im*z.im = 1-z.re*z.re := by
    rw [eq_sub_iff_add_eq,add_comm,← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  rw [real_slope hz,Complex.sq_norm,Complex.normSq_apply]
  simp [omegaStep,Complex.mul_re,Complex.mul_im]
  linear_combination (x-y)^2*hh

theorem deviation_sq (hz : ‖z‖ = 1) (c x y : ℝ) :
    ‖1 - (c:ℂ) * omegaStep z x y‖^2 =
      1 - c*slopeMag z*(y+x) + c^2*slopeMag z*((y-x)^2+slopeMag z*(x*y)) := by
  rw [mul_assoc (c^2) (slopeMag z),← step_sq hz,
    mul_assoc c (slopeMag z),← real_step hz]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

structure Geometric (f : ℕ → ℂ) (z : ℂ) : Prop where
  unit : ‖z‖ = 1
  mag : ∀ i, ‖f i‖ = 1
  next : ∀ i, f (i+1) = f i * z

def probe (f : ℕ → ℂ) (z : ℂ) (c : ℝ) (i : ℕ) := (c:ℂ) * f i * (conj z - 1)

theorem probe_sq (h : Geometric f z) (c : ℝ) (i : ℕ) :
    ‖probe f z c i‖^2 = c^2 * slopeMag z := by
  have he : conj z - 1 = conj (z-1) := by simp
  rw [probe,norm_mul,norm_mul,he,RCLike.norm_conj,h.mag,norm_sub_rev,Complex.norm_real,
    Real.norm_eq_abs,mul_one,mul_pow,sq_abs,slopeMag]

theorem probe_delta (h : Geometric f z) (c : ℝ) (l i : ℕ) :
    f i - delta (flux l (probe f z c)) i =
      f i * (1 - (c:ℂ) * omegaStep z (d l i) (d l (i+1))) := by
  have hh : z * conj z = 1 := by rw [Complex.mul_conj',h.unit]; simp
  simp only [delta,flux,probe,h.next,omegaStep]
  linear_combination -(d l (i+1):ℂ)*c*f i * hh

theorem probe_deviation (h : Geometric f z) (c : ℝ) {i : ℕ} (hi : i < l) :
    ‖f i - delta (flux l (probe f z c)) i‖^2 ≤
      1 - c*slopeMag z*(d l (i+1)+d l i) +
      c^2*slopeMag z*(1+slopeMag z*(d l i*d l (i+1))) := by
  rw [probe_delta h,norm_mul,h.mag,one_mul,deviation_sq h.unit]
  have hh : 0 ≤ slopeMag z := sq_nonneg _
  gcongr
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (d_step hi) 2).trans_eq (one_pow _)

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
variable {l : ℕ} {f : ℕ → ℂ} {z : ℂ}

theorem work_sum (h : Geometric f z) (c : ℝ) (l : ℕ) :
    work l f (probe f z c) ≤
      l - c*slopeMag z*(2*∑ i ∈ range l, d l i) +
      c^2*slopeMag z*(65*l+slopeMag z*(∑ i ∈ range l, d l i*d l (i+1))) := by
  have he : ∑ i ∈ range l, d l (i+1) = ∑ i ∈ range l, d l i := by
    have hh := (sum_range_succ' (d l) l).symm.trans (sum_range_succ (d l) l)
    simpa [d_zero,d_end] using hh
  have hh := sum_le_sum (s:=range l) (fun i hi => probe_deviation h c (mem_range.mp hi))
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,he,sum_add_distrib,
    ← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  rw [work]
  simp_rw [probe_sq h,sum_const,card_range,nsmul_eq_mul]
  linarith only [hh]

theorem work_cost (hl : 50 ≤ l) (h : Geometric f z) {c : ℝ} (hc : 0 ≤ c) :
    work l f (probe f z c) ≤
      l - c*slopeMag z*(2*(333/2000 * (l:ℝ)^2)) +
      c^2*slopeMag z*(65*l+slopeMag z*((l:ℝ)^3/30)) := by
  have hn : 0 ≤ slopeMag z := sq_nonneg _
  apply (work_sum h c l).trans
  gcongr
  · exact d_lower hl
  · exact d_next (by omega)

def response (x : ℝ) := 107/100 - (67/100)*(333/2000)^2*x/(65+x/30)

theorem response_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : response y ≤ response x := by
  unfold response
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by have := hx.trans hxy; positivity)]
  linarith only [hxy]

theorem response_max {x : ℝ} (hx : 0 ≤ x) : response x ≤ 107/100 := by
  unfold response
  exact sub_le_self _ (by positivity)

theorem response_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ response x := by
  rw [response,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith only [hx]

theorem minimize (a v : ℝ) (ha : 0 < a) (hv : 0 ≤ v) :
    let c := (333/2000)*a/(65+a^2*v/30)
    2/5*a + 67/100 * (a - c*v*(2*(333/2000 * a^2)) + c^2*v*(65*a+v*(a^3/30))) =
      a * response (a^2*v) := by
  intro c
  unfold c response
  field_simp
  ring

theorem geometric_cost (hl : 50 ≤ l) (h : Geometric f z) :
    value l f ≤ l * response ((l:ℝ)^2 * slopeMag z) := by
  let c := (333/2000)*l/(65+(l:ℝ)^2*slopeMag z/30)
  have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hn : 0 ≤ slopeMag z := sq_nonneg _
  apply (value_le l f (probe f z c)).trans
  rw [price,← minimize _ _ hp hn]
  simp only [h.mag,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (work_cost hl h
    (by unfold c; positivity : 0 ≤ c)) (by norm_num)) _

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset Real
variable {l b k : ℕ}

def major (k : ℕ) : ℝ := 131/250 + 273/500 * 240/(240+(k:ℝ)^2)

theorem major_lb (k : ℕ) : 131/250 ≤ major k :=
  le_add_of_nonneg_right (by positivity)
theorem major_pos (k : ℕ) : 0 < major k := lt_of_lt_of_le (by norm_num) (major_lb k)

theorem major_small (k : ℕ) :
    response ((143/50 * (k:ℝ))^2) ≤ major k := by
  rw [response,major]
  field_simp
  linarith only [sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)^4 by positivity]

theorem small_sine {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/6) :
    3*x ≤ sin (π*x) := by
  have hp := pi_pos
  have he := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, hp.le⟩
    (show π/6 ∈ Set.Icc 0 π from ⟨by linarith,by linarith⟩)
      (show 0 ≤ 1-6*x by linarith) (show 0 ≤ 6*x by linarith) (by ring)
  simp only [smul_eq_mul,sin_zero,sin_pi_div_six,mul_zero,zero_add] at he
  rw [show 6*x*(π/6)=π*x by ring] at he
  linarith only [he]

theorem major_sin (hb : 1400 ≤ b) (hl : 239*b ≤ 500*l) (hk : 2*k ≤ b) :
    response ((2 * (l:ℝ) * sin (π * (k/b:ℝ)))^2) ≤ major k := by
  have hb' : (1400:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hl' : 239*(b:ℝ) ≤ 500*l := by exact_mod_cast hl
  have hk' : (k:ℝ)/b ≤ 1/2 := (div_le_iff₀ hp).mpr
    (by linarith only [show 2*(k:ℝ) ≤ b by exact_mod_cast hk])
  by_cases h : (k:ℝ)/b ≤ 1/6
  · apply le_trans _ (major_small k)
    apply response_anti (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left (small_sine (by positivity) h)
      (show 0 ≤ 2*(l:ℝ) by positivity))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℝ) k),
      show 0 ≤ (b:ℝ)*k by positivity]
  have hsin : 1/2 ≤ sin (π * (k/b:ℝ)) := by
    rw [← sin_pi_div_six]
    apply sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    · linarith only [mul_le_mul_of_nonneg_left hk' pi_pos.le]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) pi_pos.le]
  apply (response_anti (show (0:ℝ) ≤ 600^2 by norm_num) _).trans
  · exact le_trans (by norm_num [response]) (major_lb k)
  apply pow_le_pow_left₀ (by norm_num)
  linarith only [hl',hb',mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg (α:=ℝ) l)]

theorem slope_chord (x : ℝ) : slopeMag (e (-x)) = (2 * sin (π*x))^2 := by
  rw [slopeMag,norm_sub_rev,e,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,sq_abs,show 2*π*(-x)/2=-(π*x) by ring,sin_neg,mul_neg,neg_sq]

def radius (b k : ℕ) := min k (b-k)

theorem phase_bound (hb : 1400 ≤ b) (hl : 239*b ≤ 500*l) (hk : k < b) :
    response ((l:ℝ)^2 * slopeMag (e (-((k:ℝ)/b)))) ≤ major (radius b k) := by
  have he : sin (π * (k/b:ℝ)) = sin (π * (radius b k / b : ℝ)) := by
    unfold radius
    rcases le_total k (b-k) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,Nat.cast_sub hk.le]
    have hp : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    rw [show π*((b-k:ℝ)/b) = π-π*(k/b:ℝ) by field_simp,sin_pi_sub]
  rw [slope_chord,he,← mul_pow,mul_left_comm]
  simpa only [mul_assoc] using major_sin hb hl (k:=radius b k) (by unfold radius; omega)

end
end DigitCover.Path
