import Mathlib

namespace RowCost

noncomputable def lag (ρ u v : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1^2+2*ρ*z.1*z.2+z.2^2-2*u*z.1-2*v*z.2

def win (ρ u v : ℝ) (z w : ℝ × ℝ) : Prop :=
  lag ρ u v z ≤ lag ρ u v w ∧ (lag ρ u v z = lag ρ u v w → w=z)

def cert (d h p q L ρ : ℝ) (A B Z : ℝ × ℝ) (edge : Prop) : Prop :=
  0 < A.1 ∧ -L ≤ A.2 ∧ A.2 ≤ 0 ∧ B.1=0 ∧ 0 < B.2 ∧
  (0 < h → 0 ≤ Z.1 ∧ 0 ≤ Z.2) ∧ (A.2 < 0 ↔ edge ∧ 0 < L) ∧
  p*A.1+q*B.1+h*Z.1=d ∧ p*A.2+q*B.2+h*Z.2=d ∧
  ∃ u v : ℝ, lag ρ u v A ≤ lag ρ u v B ∧
    (∀ w : ℝ × ℝ, -L ≤ w.2 → w.2 ≤ 0 → win ρ u v A w) ∧
    (∀ w : ℝ × ℝ, -L ≤ w.1 → w.1 ≤ 0 → win ρ u v B w) ∧
    (0 < h → ∀ w : ℝ × ℝ, win ρ u v Z w)

def tag (p q i : ℕ) : Fin 3 := if i < p then 0 else if i < p+q then 1 else 2

theorem group_interval (d a b : ℕ) (hb : b ≤ d) (P : Fin d → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ a ≤ i.val ∧ i.val < b) :
    (Finset.univ.filter P).card = b-a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Ico.mpr ((hP i).mp (Finset.mem_filter.mp hi).2)
  · intro i _ j _ he
    exact Fin.ext he
  · intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    let i : Fin d := ⟨j, hu.trans_le hb⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP i).mpr ⟨hl, hu⟩⟩, rfl⟩

theorem tag_count (d h p q : ℕ) (hd : p+q+h=d) :
    ∀ c : Fin 3, (Finset.univ.filter fun i : Fin d => tag p q i.val = c).card = ![p,q,h] c := by
  intro c
  fin_cases c
  · change (Finset.univ.filter fun i : Fin d => tag p q i.val = 0).card = p
    rw [group_interval d 0 p (by omega) _]
    · omega
    · intro i
      unfold tag
      split_ifs <;> norm_num <;> omega
  · change (Finset.univ.filter fun i : Fin d => tag p q i.val = 1).card = q
    rw [group_interval d p (p+q) (by omega) _]
    · omega
    · intro i
      unfold tag
      split_ifs <;> norm_num <;> omega
  · change (Finset.univ.filter fun i : Fin d => tag p q i.val = 2).card = h
    rw [group_interval d (p+q) d le_rfl _]
    · omega
    · intro i
      unfold tag
      split_ifs <;> norm_num <;> omega

theorem arrange (d h p q : ℕ) (hd : p+q+h=d) (g : Fin d → Fin 3)
    (hg : ∀ c : Fin 3, (Finset.univ.filter fun i => g i=c).card = ![p,q,h] c) :
    ∃ e : Equiv.Perm (Fin d), ∀ i, g i = tag p q (e i).val := by
  let t : Fin d → Fin 3 := fun i => tag p q i.val
  have cnt (c : Fin 3) : Fintype.card {i // g i = c} = Fintype.card {i // t i = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hg c).trans (tag_count d h p q hd c).symm
  let E (c : Fin 3) := Fintype.equivOfCardEq (cnt c)
  refine ⟨Equiv.ofFiberEquiv (f := g) (g := t) E, fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map (f := g) (g := t) E i).symm

theorem groups (d h : ℕ) (hh : h ≤ d) (x y : Fin d → ℝ)
    (hs : (Finset.univ.filter (fun i => 0 < x i ∧ 0 < y i)).card ≤ h) :
    ∃ g : Fin d → Fin 3, (Finset.univ.filter fun i => g i=2).card=h ∧
      (∀ i, g i=0 → y i ≤ 0) ∧ (∀ i, g i=1 → x i ≤ 0) := by
  obtain ⟨T, hT, _, hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset (fun i => 0 < x i ∧ 0 < y i) Finset.univ) hs (by simpa using hh)
  let g : Fin d → Fin 3 := fun i => if i ∈ T then 2 else if y i ≤ 0 then 0 else 1
  refine ⟨g, ?_, ?_, ?_⟩
  · suffices (Finset.univ.filter fun i => g i = 2) = T by rw [this, hc]
    ext i
    by_cases ht : i ∈ T
    · simp [g, ht]
    · by_cases hy : y i ≤ 0 <;> simp [g, ht, hy]
  · intro i hi
    by_contra hn
    by_cases ht : i ∈ T <;> simp [g, ht, hn] at hi
  · intro i hi
    by_contra! hx
    have hy : 0 < y i := by
      by_contra! hn
      by_cases ht : i ∈ T <;> simp [g, ht, hn] at hi
    have ht : i ∈ T := hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩)
    simp [g, ht] at hi

theorem edge_win (ρ u v : ℝ) (z w : ℝ × ℝ) (hρ : 0 < ρ) (hr : ρ < 1)
    (hlin : 0 ≤ (z.1+ρ*z.2-u)*(w.1-z.1)+(ρ*z.1+z.2-v)*(w.2-z.2)) :
    win ρ u v z w := by
  have hdiff :
      (1-ρ)*((w.1-z.1)^2+(w.2-z.2)^2) ≤ lag ρ u v w - lag ρ u v z := by
    unfold lag
    linarith only [hlin, mul_nonneg hρ.le (sq_nonneg ((w.1-z.1)+(w.2-z.2)))]
  have hsq := add_nonneg (sq_nonneg (w.1-z.1)) (sq_nonneg (w.2-z.2))
  have hpos := sub_pos.mpr hr
  refine ⟨sub_nonneg.mp ((mul_nonneg hpos.le hsq).trans hdiff), fun he => ?_⟩
  have heq : (w.1-z.1)^2 + (w.2-z.2)^2 = 0 := by
    by_contra hne
    have hlt := mul_pos hpos (lt_of_le_of_ne hsq (Ne.symm hne))
    linarith only [hlt, hdiff, he]
  have h₁ := sq_nonneg (w.1-z.1)
  have h₂ := sq_nonneg (w.2-z.2)
  apply Prod.ext
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [heq, h₁, h₂]))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [heq, h₁, h₂]))

theorem edge_cert (d p q L ρ : ℝ) (Z : ℝ × ℝ) (hd : d=p+q) (hp : 0 < p) (hq : 0 < q)
    (hL : 0 ≤ L) (he : p/q < ρ) (hr : ρ < 1) :
    let b := min L (ρ*q/p-1)
    cert d 0 p q L ρ (d/p,-b) (0,(d+p*b)/q) Z True := by
  intro b
  let U := d/p
  let V := (d+p*b)/q
  have hd0 : 0 < d := hd.symm ▸ add_pos hp hq
  have hρ : 0 < ρ := (div_pos hp hq).trans he
  have hbase : 0 < ρ*q/p-1 := sub_pos.mpr ((lt_div_iff₀ hp).mpr
    (by simpa only [one_mul] using (div_lt_iff₀ hq).mp he))
  have hb : 0 ≤ b := le_min hL hbase.le
  have hbL : b ≤ L := min_le_left _ _
  have hU : 0 < U := div_pos hd0 hp
  have hV : 0 < V := div_pos (add_pos_of_pos_of_nonneg hd0 (mul_nonneg hp.le hb)) hq
  have hgap : ρ*U - b - V = (ρ*q/p-1-b)*d/q := by
    unfold U V
    rw [hd]
    field_simp
    ring
  have hbound : b+V ≤ ρ*U := by
    have ht : 0 ≤ ρ*q/p-1-b := sub_nonneg.mpr (min_le_right _ _)
    have hv := div_nonneg (mul_nonneg ht hd0.le) hq.le
    linarith only [hgap, hv]
  have hlt : b+V < U := hbound.trans_lt (mul_lt_of_lt_one_left hU hr)
  change cert d 0 p q L ρ (U,-b) (0,V) Z True
  refine ⟨hU, neg_le_neg hbL, neg_nonpos.mpr hb, rfl, hV, ?_, ?_, ?_, ?_,
    U-ρ*b, V, ?_, ?_, ?_, ?_⟩
  · exact fun h => False.elim (lt_irrefl _ h)
  · simp [b, lt_min_iff, hbase]
  · change p*U + q*0 + 0*Z.1 = d
    rw [show p*U = d from mul_div_cancel₀ _ hp.ne']
    ring
  · change p*(-b) + q*V + 0*Z.2 = d
    rw [show q*V = d+p*b from mul_div_cancel₀ _ hq.ne']
    ring
  · have hsq := pow_le_pow_left₀ (add_nonneg hb hV.le) hlt.le 2
    simp only [lag]
    linarith only [hsq]
  · intro w hw _
    apply edge_win _ _ _ _ _ hρ hr
    have hlin : 0 ≤ (ρ*U-b-V)*(w.2+b) := by
      rcases min_choice L (ρ*q/p-1) with hb' | hb'
      · have heq : b = L := hb'
        exact mul_nonneg (by linarith only [hbound]) (by linarith only [heq, hw])
      · have heq : b = ρ*q/p-1 := hb'
        have hz : ρ*U-b-V = 0 := by rw [hgap, sub_eq_zero.mpr heq.symm, zero_mul, zero_div]
        rw [hz, zero_mul]
    dsimp only
    linarith only [hlin]
  · intro w _ hw
    apply edge_win _ _ _ _ _ hρ hr
    have hh : ρ*V - (U-ρ*b) ≤ 0 := by
      linarith only [hlt, mul_lt_of_lt_one_left (add_pos_of_nonneg_of_pos hb hV) hr]
    dsimp only
    linarith only [mul_nonneg_of_nonpos_of_nonpos hh hw]
  · exact fun h => False.elim (lt_irrefl _ h)

lemma reg_win (ρ u v : ℝ) (ht : 0 < 1-ρ^2) (z w : ℝ × ℝ)
    (hg : 0 ≤ (z.1+ρ*z.2-u)*(w.1-z.1)+(z.2+ρ*z.1-v)*(w.2-z.2)) :
    win ρ u v z w := by
  have he : lag ρ u v w - lag ρ u v z =
      (w.1-z.1 + ρ*(w.2-z.2))^2 + (1-ρ^2)*(w.2-z.2)^2 +
      2*((z.1+ρ*z.2-u)*(w.1-z.1)+(z.2+ρ*z.1-v)*(w.2-z.2)) := by
    unfold lag
    ring
  have hx := sq_nonneg (w.1-z.1 + ρ*(w.2-z.2))
  have hy := mul_nonneg ht.le (sq_nonneg (w.2-z.2))
  refine ⟨by linarith only [he,hx,hy,hg], ?_⟩
  intro e
  have hy0 : (1-ρ^2)*(w.2-z.2)^2 = 0 := by linarith only [he,hx,hy,hg,e]
  have hx0 : (w.1-z.1 + ρ*(w.2-z.2))^2 = 0 := by linarith only [he,hx,hy,hg,e]
  have ey := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy0).resolve_left ht.ne')
  have ex := sq_eq_zero_iff.mp hx0
  rw [ey,mul_zero,add_zero] at ex
  exact Prod.ext (sub_eq_zero.mp ex) (sub_eq_zero.mp ey)

lemma reg_cert (d h p q L ρ α β x y : ℝ) (ht : 0 < 1-ρ^2) (hL : 0 ≤ L)
    (hb : 0 < β) (hab : β ≤ α) (ha' : 0 ≤ α-ρ*β) (hb' : 0 ≤ β-ρ*α)
    (hx : x*(1-ρ^2) = α-ρ*β) (hy : y*(1-ρ^2) = β-ρ*α)
    (ha : p*α+h*x=d) (he : q*β+h*y=d) :
    cert d h p q L ρ (α,0) (0,β) (x,y) False := by
  refine ⟨hb.trans_le hab, neg_nonpos.mpr hL, le_rfl, rfl, hb, ?_, ?_, ?_, ?_,
    α, β, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨nonneg_of_mul_nonneg_left (ha'.trans hx.ge) ht,
      nonneg_of_mul_nonneg_left (hb'.trans hy.ge) ht⟩
  · simp
  · simpa using ha
  · simpa using he
  · have hsq := pow_le_pow_left₀ hb.le hab 2
    unfold lag
    dsimp
    linarith only [hsq]
  · intro w _ hw
    apply reg_win ρ α β ht
    simpa using mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hb')) hw
  · intro w _ hw
    apply reg_win ρ α β ht
    simpa using mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp ha')) hw
  · intro _ w
    have hx' : x+ρ*y = α := by
      apply mul_right_cancel₀ ht.ne'
      rw [add_mul,mul_assoc,hx,hy]
      ring
    have hy' : y+ρ*x = β := by
      apply mul_right_cancel₀ ht.ne'
      rw [add_mul,mul_assoc,hx,hy]
      ring
    apply reg_win ρ α β ht
    simp [hx',hy']

theorem regular (d h p q L ρ : ℝ) (hd : 0 < d) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hq : 0 < q) (hpq : p ≤ q) (hL : 0 ≤ L) (hρ : -1 < ρ) (hρ' : ρ < 1)
    (hph : 0 < p+h) (hb : ρ*q < p+h ∨ (ρ*q = p+h ∧ 0 < p)) :
    let r := h/(1-ρ^2)
    let D := (p+r)*(q+r)-(ρ*r)^2
    let α := d*(q+r+ρ*r)/D
    let β := d*(p+r+ρ*r)/D
    cert d h p q L ρ (α,0) (0,β) ((α-ρ*β)/(1-ρ^2),(β-ρ*α)/(1-ρ^2)) False := by
  intro r D α β
  have ht : 0 < 1-ρ^2 := by linarith only [mul_pos (sub_pos.mpr hρ') (sub_pos.mpr hρ)]
  have hr : 0 ≤ r := div_nonneg hh ht.le
  have he : r*(1-ρ^2) = h := div_mul_cancel₀ _ ht.ne'
  have hpr : 0 < p+r := by linarith only [he,hph,mul_nonneg hr (sq_nonneg ρ)]
  have hD : 0 < D := by
    have eq : D = (p+r)*q + p*r + h*r := by
      unfold D
      rw [← he]
      ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hpr hq)
      (mul_nonneg hp hr)) (mul_nonneg hh hr)
  have haD : α * D = d*(q+r+ρ*r) := div_mul_cancel₀ _ hD.ne'
  have hbD : β * D = d*(p+r+ρ*r) := div_mul_cancel₀ _ hD.ne'
  have hb0 : 0 < β := by
    have hrp : 0 < 1+ρ := by linarith only [hρ]
    refine div_pos (mul_pos hd ?_) hD
    rcases hr.eq_or_lt with h0|h0
    · rw [← h0,mul_zero,add_zero,add_zero]
      linarith only [hpr,h0]
    · linarith only [hp,mul_pos hrp h0]
  have hab : β ≤ α := by
    apply le_of_mul_le_mul_right _ hD
    rw [haD,hbD]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpq]) hd.le
  have ha' : 0 ≤ α-ρ*β := by linarith only [hab,mul_pos (sub_pos.mpr hρ') hb0]
  have hb' : 0 ≤ β-ρ*α := by
    have heq : (β-ρ*α)*D = d*(p+h-ρ*q) := by
      rw [sub_mul,mul_assoc,hbD,haD,← he]
      ring
    have hle : ρ*q ≤ p+h := hb.elim (fun h => h.le) (fun h => h.1.le)
    exact nonneg_of_mul_nonneg_left ((mul_nonneg hd.le (sub_nonneg.mpr hle)).trans heq.ge) hD
  have hshift (x : ℝ) : h * (x/(1-ρ^2)) = r*x := by
    rw [← he,mul_assoc,mul_comm (1-ρ^2),div_mul_cancel₀ _ ht.ne']
  refine reg_cert d h p q L ρ α β _ _ ht hL hb0 hab ha' hb'
    (div_mul_cancel₀ _ ht.ne') (div_mul_cancel₀ _ ht.ne') ?_ ?_
  · rw [hshift]
    apply mul_right_cancel₀ hD.ne'
    rw [add_mul,mul_assoc p α D,mul_assoc r _ D,sub_mul,mul_assoc ρ β D,haD,hbD]
    unfold D
    ring
  · rw [hshift]
    apply mul_right_cancel₀ hD.ne'
    rw [add_mul,mul_assoc q β D,mul_assoc r _ D,sub_mul,mul_assoc ρ α D,haD,hbD]
    unfold D
    ring

variable {d h p q : ℕ} {A B Z : ℝ × ℝ} {ρ L : ℝ} {edge : Prop}

def cnt (g : Fin d → Fin 3) (c : Fin 3) := (Finset.univ.filter fun i => g i=c).card

def pick (A B Z : ℝ × ℝ) (g : Fin d → Fin 3) (i : Fin d) :=
  if g i = 0 then A else if g i = 1 then B else Z

def design (d p q : ℕ) (A B Z : ℝ × ℝ) := pick A B Z (fun i : Fin d => tag p q i.val)

def feasible (h : ℕ) (L : ℝ) (W : Fin d → ℝ × ℝ) : Prop :=
  (∀ i, -L ≤ (W i).1 ∧ -L ≤ (W i).2) ∧ (∑ i, (W i).1) = d ∧ (∑ i, (W i).2) = d ∧
  (Finset.univ.filter fun i => 0 < (W i).1 ∧ 0 < (W i).2).card ≤ h

noncomputable def score (ρ : ℝ) (W : Fin d → ℝ × ℝ) :=
  ∑ i, lag ρ 0 0 (W i)

theorem sum_pick (g : Fin d → Fin 3) (A B Z : ℝ × ℝ) (F : ℝ × ℝ → ℝ) :
    ∑ i, F (pick A B Z g i) = (cnt g 0:ℝ)*F A + (cnt g 1:ℝ)*F B + (cnt g 2:ℝ)*F Z := by
  have he (i : Fin d) : F (pick A B Z g i) =
      (if g i = 0 then F A else 0) + (if g i = 1 then F B else 0) +
      (if g i = 2 then F Z else 0) := by
    unfold pick
    generalize g i = x
    fin_cases x <;> simp
  simp_rw [he]
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,cnt]

theorem sum_cnt (g : Fin d → Fin 3) : cnt g 0+cnt g 1+cnt g 2=d := by
  have he := sum_pick g (0,0) (0,0) (0,0) (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he.symm

theorem positive_group {g : Fin d → Fin 3} {i : Fin d} {c : Fin 3}
    (hi : g i = c) : 0 < cnt g c :=
  Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem sum_design (hd : p+q+h=d) (A B Z : ℝ × ℝ) (F : ℝ × ℝ → ℝ) :
    ∑ i, F (design d p q A B Z i) = (p:ℝ)*F A + (q:ℝ)*F B + (h:ℝ)*F Z := by
  have hc : ∀ c : Fin 3, cnt (fun i : Fin d => tag p q i.val) c = ![p,q,h] c :=
    tag_count d h p q hd
  unfold design
  rw [sum_pick,hc,hc,hc]
  rfl

theorem feasible_design (hd : p+q+h=d) (hL : 0 ≤ L)
    (hc : cert d h p q L ρ A B Z edge) : feasible h L (design d p q A B Z) := by
  obtain ⟨ha,ha2,ha',hb,hb',hz,_,hx,hy,_⟩ := hc
  let g := fun i : Fin d => tag p q i.val
  have hg : cnt g 2 = h := tag_count d h p q hd 2
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change -L ≤ (pick A B Z g i).1 ∧ -L ≤ (pick A B Z g i).2
    unfold pick
    have hh : g i = 2 → 0 ≤ Z.1 ∧ 0 ≤ Z.2 := by
      intro hi
      have h2 : 0 < h := (positive_group hi).trans_eq hg
      exact hz (by exact_mod_cast h2)
    generalize g i = c at hh ⊢
    fin_cases c <;> simp at hh ⊢ <;> constructor <;> linarith
  · exact (sum_design hd A B Z Prod.fst).trans hx
  · exact (sum_design hd A B Z Prod.snd).trans hy
  · apply le_trans _ hg.le
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change 0 < (pick A B Z g i).1 at h1
    change 0 < (pick A B Z g i).2 at h2
    unfold pick at h1 h2
    generalize g i = c at h1 h2 ⊢
    fin_cases c <;> simp at h1 h2 ⊢ <;> linarith

theorem sum_lag {W : Fin d → ℝ × ℝ} (hw : feasible h L W) (ρ u v : ℝ) :
    ∑ i, lag ρ u v (W i) = score ρ W - 2*u*d - 2*v*d := by
  have he (i : Fin d) : lag ρ u v (W i) =
      lag ρ 0 0 (W i) - 2*u*(W i).1 - 2*v*(W i).2 := by simp [lag]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    hw.2.1,hw.2.2.1]
  rfl


theorem ordered {W : Fin d → ℝ × ℝ} (hd : p+q+h=d) (hL : 0 ≤ L)
    (hc : cert d h p q L ρ A B Z edge) (hw : feasible h L W)
    (g : Fin d → Fin 3) (h2 : cnt g 2=h) (h0 : cnt g 0 ≤ p)
    (ha : ∀ i, g i=0 → (W i).2 ≤ 0) (hb : ∀ i, g i=1 → (W i).1 ≤ 0) :
    score ρ (design d p q A B Z) ≤ score ρ W ∧
    (score ρ (design d p q A B Z) = score ρ W →
      ∃ e : Equiv.Perm (Fin d), W = design d p q A B Z ∘ e) := by
  have hy := feasible_design hd hL hc
  obtain ⟨ha1,_,_,hb1,_,_,_,hx,_,u,v,hab,hA,hB,hZ⟩ := hc
  have hi (i) : win ρ u v (pick A B Z g i) (W i) := by
    unfold pick
    split
    · rename_i he
      exact hA _ (hw.1 i).2 (ha i he)
    · split
      · rename_i he
        exact hB _ (hw.1 i).1 (hb i he)
      · have he : g i = 2 := by omega
        have hh := (positive_group he).trans_eq h2
        exact hZ (by exact_mod_cast hh) _
  have hcnt := sum_cnt g
  have hcnt' : (cnt g 0:ℝ)+cnt g 1 = (p:ℝ)+q := by exact_mod_cast (by omega : cnt g 0+cnt g 1=p+q)
  have h0' : (cnt g 0:ℝ) ≤ p := by exact_mod_cast h0
  have hfirst : (∑ i, lag ρ u v (design d p q A B Z i)) ≤
      ∑ i, lag ρ u v (pick A B Z g i) := by
    rw [sum_design hd,sum_pick,h2]
    have ht := congrArg (fun z => z*lag ρ u v B) hcnt'
    linarith only [ht,mul_nonneg (sub_nonneg.mpr h0') (sub_nonneg.mpr hab)]
  have hsecond := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => lag ρ u v (pick A B Z g i)) (g := fun i => lag ρ u v (W i))
    (fun i _ => (hi i).1)
  have hy' := sum_lag hy ρ u v
  have hw' := sum_lag hw ρ u v
  constructor
  · linarith only [hy',hw',hfirst,hsecond]
  intro heq
  have heq' : (∑ i, lag ρ u v (pick A B Z g i)) = ∑ i, lag ρ u v (W i) := by
    linarith only [hy',hw',hfirst,hsecond,heq]
  have he : W = pick A B Z g := by
    funext i
    exact (hi i).2 ((Finset.sum_eq_sum_iff_of_le (fun j _ => (hi j).1)).mp heq' i (Finset.mem_univ i))
  have hsum := hw.2.1
  rw [he,sum_pick g A B Z Prod.fst,h2,hb1] at hsum
  rw [hb1] at hx
  have hcard : (cnt g 0:ℝ) = p :=
    mul_right_cancel₀ ha1.ne' (by linarith only [hx,hsum] : (cnt g 0:ℝ)*A.1 = (p:ℝ)*A.1)
  have hp : cnt g 0=p := by exact_mod_cast hcard
  have hq : cnt g 1=q := by omega
  have htag : ∀ c : Fin 3, cnt g c = ![p,q,h] c := by
    intro c
    fin_cases c
    · exact hp
    · exact hq
    · exact h2
  obtain ⟨e,he'⟩ := arrange d h p q hd g htag
  refine ⟨e,?_⟩
  rw [he]
  funext i
  simp only [Function.comp_apply,design,pick,he']


def flipRows (W : Fin d → ℝ × ℝ) := fun i => ((W i).2,(W i).1)

theorem flip_score (ρ : ℝ) (W : Fin d → ℝ × ℝ) : score ρ (flipRows W) = score ρ W := by
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [lag,flipRows]
  ring

theorem flip_feasible {W : Fin d → ℝ × ℝ} (hw : feasible h L W) :
    feasible h L (flipRows W) := by
  refine ⟨fun i => (hw.1 i).symm,hw.2.2.1,hw.2.1,?_⟩
  simpa only [flipRows,and_comm] using hw.2.2.2

theorem compare_rows {W : Fin d → ℝ × ℝ} (hd : p+q+h=d) (hq : q ≤ p+1) (hL : 0 ≤ L)
    (hc : cert d h p q L ρ A B Z edge) (hw : feasible h L W) :
    score ρ (design d p q A B Z) ≤ score ρ W ∧
    (score ρ (design d p q A B Z) = score ρ W →
      ∃ e : Equiv.Perm (Fin d), W = design d p q A B Z ∘ e ∨ flipRows W = design d p q A B Z ∘ e) := by
  obtain ⟨g,hg,ha,hb⟩ := groups d h (by omega) (fun i => (W i).1) (fun i => (W i).2) hw.2.2.2
  change cnt g 2 = h at hg
  by_cases h0 : cnt g 0 ≤ p
  · obtain ⟨hs,he⟩ := ordered hd hL hc hw g hg h0 ha hb
    refine ⟨hs,fun h' => ?_⟩
    obtain ⟨e,heq⟩ := he h'
    exact ⟨e,Or.inl heq⟩
  let g' := fun i => Equiv.swap (0 : Fin 3) 1 (g i)
  have hiff (i : Fin d) (c : Fin 3) : g' i = c ↔ g i = Equiv.swap (0 : Fin 3) 1 c := by
    unfold g'
    generalize g i = a
    fin_cases a <;> fin_cases c <;> decide
  have hzero (i) : g' i = 0 ↔ g i = 1 := by rw [hiff]; simp
  have hone (i) : g' i = 1 ↔ g i = 0 := by rw [hiff]; simp
  have htwo (i) : g' i = 2 ↔ g i = 2 := by
    rw [hiff,show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
  have hg' : cnt g' 2=h := by simpa only [cnt,htwo] using hg
  have h0' : cnt g' 0 ≤ p := by
    have ht : cnt g' 0 = cnt g 1 := by simp only [cnt,hzero]
    have := sum_cnt g
    omega
  obtain ⟨hs,he⟩ := ordered hd hL hc (flip_feasible hw) g' hg' h0'
    (fun i hi => hb i ((hzero i).mp hi)) (fun i hi => ha i ((hone i).mp hi))
  rw [flip_score] at hs he
  refine ⟨hs,fun h' => ?_⟩
  obtain ⟨e,heq⟩ := he h'
  exact ⟨e,Or.inr heq⟩

theorem dips (hd : p+q+h=d) (hp : edge → 0 < p)
    (hc : cert d h p q L ρ A B Z edge) :
    (∃ i, (design d p q A B Z i).1 < 0 ∨ (design d p q A B Z i).2 < 0) ↔ edge ∧ 0 < L := by
  obtain ⟨ha,_,_,hb,hb',hz,he,_⟩ := hc
  constructor
  · rintro ⟨i,hi⟩
    unfold design pick tag at hi
    by_cases hl : i.val < p
    · simp [hl,not_lt.mpr ha.le] at hi
      exact he.mp hi
    by_cases hu : i.val < p+q
    · simp [hl,hu,hb,not_lt.mpr hb'.le] at hi
    have hh : 0 < h := by omega
    obtain ⟨h1,h2⟩ := hz (by exact_mod_cast hh)
    simp [hl,hu,not_lt.mpr h1,not_lt.mpr h2] at hi
  · intro h'
    have hl := hp h'.1
    exact ⟨⟨0,by omega⟩,Or.inr (by simpa [design,pick,tag,hl] using he.mpr h')⟩


def admissible (h : ℕ) (l : ℝ) (f g : Fin d → ℝ) :=
  (∀ i, 0 ≤ f i ∧ 0 ≤ g i) ∧ (∑ i, f i)=d ∧ (∑ i, g i)=d ∧
    (Finset.univ.filter (fun i => l < f i ∧ l < g i)).card ≤ h

noncomputable def energy (ρ : ℝ) (f g : Fin d → ℝ) :=
  (∑ i, ((f i-1)^2+2*ρ*(f i-1)*(g i-1)+(g i-1)^2))/(d:ℝ)

noncomputable def restore (l x : ℝ) := l+(1-l)*x
noncomputable def rowX (l : ℝ) (W : Fin d → ℝ × ℝ) := fun i => restore l (W i).1
noncomputable def rowY (l : ℝ) (W : Fin d → ℝ × ℝ) := fun i => restore l (W i).2

theorem scale_sum (l : ℝ) (hl : l < 1) (f : Fin d → ℝ) :
    (∑ i, restore l (f i)) = d ↔ (∑ i, f i) = d := by
  have hu : 0 < 1-l := by linarith
  simp only [restore,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,← Finset.mul_sum]
  constructor
  · intro h
    exact mul_left_cancel₀ hu.ne' (by linarith only [h] :
      (1-l)*(∑ i, f i) = (1-l)*d)
  · intro h
    rw [h]
    ring

theorem scale_feasible (l : ℝ) (hl : l < 1) (W : Fin d → ℝ × ℝ) :
    admissible h l (rowX l W) (rowY l W) ↔ feasible h (l/(1-l)) W := by
  have hpos : 0 < 1-l := by linarith
  have h0 (a : ℝ) : 0 ≤ restore l a ↔ -(l/(1-l)) ≤ a := by
    rw [← neg_div,div_le_iff₀ hpos]
    unfold restore
    constructor <;> intro hu <;> linarith only [hu]
  have h1 (a : ℝ) : l < restore l a ↔ 0 < a := by
    rw [restore,lt_add_iff_pos_right,mul_pos_iff_of_pos_left hpos]
  unfold admissible feasible rowX rowY
  rw [scale_sum l hl (fun i => (W i).1),scale_sum l hl (fun i => (W i).2)]
  simp only [h0,h1]

theorem scale_energy (l : ℝ) {W : Fin d → ℝ × ℝ} (hw : feasible h L W) (ρ : ℝ) :
    energy ρ (rowX l W) (rowY l W) =
      (1-l)^2 * (score ρ W - (2+2*ρ)*d) / d := by
  have hh (i : Fin d) :
      (rowX l W i-1)^2 + 2*ρ*(rowX l W i-1)*(rowY l W i-1)+(rowY l W i-1)^2 =
      (1-l)^2 * (lag ρ 0 0 (W i) - (2+2*ρ)*(W i).1 - (2+2*ρ)*(W i).2 + (2+2*ρ)) := by
    simp only [rowX,rowY,restore,lag]
    ring
  unfold energy
  simp_rw [hh]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum, hw.2.1,hw.2.2.1]
  simp only [score,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem perm_energy (ρ : ℝ) (f g : Fin d → ℝ) (e : Equiv.Perm (Fin d)) :
    energy ρ (f ∘ e) (g ∘ e) = energy ρ f g := by
  unfold energy
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e (fun i => (f i-1)^2+2*ρ*(f i-1)*(g i-1)+(g i-1)^2)]

theorem swap_energy (ρ : ℝ) (f g : Fin d → ℝ) : energy ρ f g = energy ρ g f := by
  unfold energy
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  ring


def conclusion (h : ℕ) (l ρ : ℝ) (edge : Prop) (x y : Fin d → ℝ) :=
  admissible h l x y ∧ ∀ f g, admissible h l f g → energy ρ x y ≤ energy ρ f g ∧
    (energy ρ x y = energy ρ f g ↔ ∃ e : Equiv.Perm (Fin d),
      (f=x ∘ e ∧ g=y ∘ e) ∨ (g=x ∘ e ∧ f=y ∘ e)) ∧
    (energy ρ x y = energy ρ f g → ((∃ i, min (f i) (g i) < l) ↔ edge ∧ 0 < l))

theorem attain_rows (l : ℝ) (hl : l < 1) (f g : Fin d → ℝ) :
    ∃ W : Fin d → ℝ × ℝ, f=rowX l W ∧ g=rowY l W := by
  have hne : 1-l ≠ 0 := sub_ne_zero.mpr hl.ne'
  refine ⟨fun i => ((f i-l)/(1-l),(g i-l)/(1-l)),?_,?_⟩ <;>
    funext i <;> simp [rowX,rowY,restore,mul_div_cancel₀ _ hne]

theorem result (l : ℝ) (hl : 0 ≤ l) (hl1 : l < 1) (hd : p+q+h=d) (hd0 : 0 < d)
    (hq : q ≤ p+1) (hp : edge → 0 < p) (hc : cert d h p q (l/(1-l)) ρ A B Z edge) :
    conclusion h l ρ edge (rowX l (design d p q A B Z)) (rowY l (design d p q A B Z)) := by
  let V := design d p q A B Z
  have hlp : 0 < 1-l := sub_pos.mpr hl1
  have hL := div_nonneg hl hlp.le
  have hv : feasible h (l/(1-l)) V := feasible_design hd hL hc
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd0
  refine ⟨(scale_feasible l hl1 V).mpr hv,?_⟩
  intro f g hfg
  obtain ⟨W,rfl,rfl⟩ := attain_rows l hl1 f g
  have hw := (scale_feasible l hl1 W).mp hfg
  obtain ⟨hcomp,heq⟩ := compare_rows hd hq hL hc hw
  have hiff : energy ρ (rowX l V) (rowY l V) = energy ρ (rowX l W) (rowY l W) ↔
      score ρ V = score ρ W := by
    rw [scale_energy l hv,scale_energy l hw]
    constructor
    · intro he
      have hz := (div_left_inj₀ hdp.ne').mp he
      have he' := mul_left_cancel₀ (by positivity : (1-l)^2 ≠ 0) hz
      linarith only [he']
    · intro he
      rw [he]
  constructor
  · rw [scale_energy l hv,scale_energy l hw]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hcomp (le_refl _)) (sq_nonneg _)) hdp.le
  constructor
  · constructor
    · intro he
      obtain ⟨e,hwe|hwe⟩ := heq (hiff.mp he)
      · exact ⟨e,Or.inl ⟨by rw [hwe];rfl,by rw [hwe];rfl⟩⟩
      · exact ⟨e,Or.inr ⟨congrArg (rowX l) hwe,congrArg (rowY l) hwe⟩⟩
    · rintro ⟨e,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
      · rw [h₁,h₂,perm_energy]
      · rw [h₁,h₂,perm_energy,swap_energy]
  · intro he
    obtain ⟨e,hwe⟩ := heq (hiff.mp he)
    have hdip : (∃ i, (W i).1 < 0 ∨ (W i).2 < 0) ↔ (∃ i, (V i).1 < 0 ∨ (V i).2 < 0) := by
      have hh (i : Fin d) : ((W i).1 < 0 ∨ (W i).2 < 0) ↔
          ((V (e i)).1 < 0 ∨ (V (e i)).2 < 0) := by
        rcases hwe with he'|he'
        · rw [he'];rfl
        · have hi : ((W i).2,(W i).1) = V (e i) := congrFun he' i
          rw [← hi]; exact or_comm
      simp_rw [hh]
      constructor
      · rintro ⟨i,h⟩
        exact ⟨e i,h⟩
      · rintro ⟨i,h⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        exact ⟨j,h⟩
    have hlower (a : ℝ) : restore l a < l ↔ a < 0 := by
      rw [restore,add_lt_iff_neg_left]
      exact ⟨fun h => lt_of_not_ge (fun hh => h.not_ge (mul_nonneg hlp.le hh)),
        fun h => mul_neg_of_pos_of_neg hlp h⟩
    have hpos : 0 < l/(1-l) ↔ 0 < l := by rw [lt_div_iff₀ hlp,zero_mul]
    simp only [rowX,rowY,min_lt_iff,hlower]
    rw [hdip]
    unfold V
    rw [dips hd hp hc,hpos]

end RowCost

theorem Conjectures.TwinPrimes.SharpCostForTwoRowsWithLimitedSimultaneousCoverage : (by
  classical
  exact
    ∀ d h : ℕ, 2 ≤ d → h < d → ∀ l ρ : ℝ, 0 ≤ l → l < 1 → -1 < ρ → ρ < 1 →
    let p := (d-h)/2
    let q := d-h-p
    let P := (p:ℝ)
    let Q := (q:ℝ)
    let r := h/(1-ρ^2)
    let D := (P+r)*(Q+r)-(ρ*r)^2
    let α := d*(Q+r+ρ*r)/D
    let β := d*(P+r+ρ*r)/D
    let edge := h=0 ∧ P/Q < ρ
    let b := min (l/(1-l)) (ρ*Q/P-1)
    let A : ℝ × ℝ := if edge then ((d:ℝ)/P,-b) else (α,0)
    let B : ℝ × ℝ := if edge then (0,(d+P*b)/Q) else (0,β)
    let Z := ((α-ρ*β)/(1-ρ^2),(β-ρ*α)/(1-ρ^2))
    let Y := fun i : Fin d => if i.val < p then A else if i.val < p+q then B else Z
    let x := fun i => l+(1-l)*(Y i).1
    let y := fun i => l+(1-l)*(Y i).2
    let ok := fun f g : Fin d → ℝ => (∀ i, 0 ≤ f i ∧ 0 ≤ g i) ∧ (∑ i, f i)=d ∧ (∑ i, g i)=d ∧
     (Finset.univ.filter (fun i => l < f i ∧ l < g i)).card ≤ h
    let E := fun f g : Fin d → ℝ => (∑ i, ((f i-1)^2+2*ρ*(f i-1)*(g i-1)+(g i-1)^2))/(d:ℝ)
    ok x y ∧ ∀ f g, ok f g → E x y ≤ E f g ∧
    (E x y=E f g ↔ ∃ e : Equiv.Perm (Fin d), (f=x ∘ e ∧ g=y ∘ e) ∨ (g=x ∘ e ∧ f=y ∘ e)) ∧
    (E x y=E f g → ((∃ i, min (f i) (g i) < l) ↔ edge ∧ 0 < l))) := by
  classical
  intro d h hd hh l ρ hl hl1 hρ hρ' p q P Q r D α β edge b A B Z Y x y ok E
  have hsum : p+q+h=d := by unfold q p; omega
  have hpq : p ≤ q := by unfold q p; omega
  have hqp : q ≤ p+1 := by unfold q p; omega
  have hq : 0 < q := by unfold q p; omega
  have hp : h=0 → 0 < p := by unfold p; omega
  have hph : 0 < p+h := by omega
  have hd0 : 0 < d := by omega
  have hQ : 0 < Q := by unfold Q; exact_mod_cast hq
  have hP : 0 ≤ P := by positivity
  have hL : 0 ≤ l/(1-l) := div_nonneg hl (by linarith)
  have hc : RowCost.cert d h P Q (l/(1-l)) ρ A B Z edge := by
    by_cases he : edge
    · have hh0 : h=0 := he.1
      have hh' : (h:ℝ)=0 := by exact_mod_cast hh0
      have hP0 : 0 < P := by unfold P; exact_mod_cast hp hh0
      have hd' : (d:ℝ) = P+Q := by unfold P Q; exact_mod_cast (by omega : d=p+q)
      have ha : A = ((d:ℝ)/P,-b) := ite_eq_left he
      have hb : B = (0,((d:ℝ)+P*b)/Q) := ite_eq_left he
      rw [ha,hb,hh',show edge = True from propext (iff_true_intro he)]
      exact RowCost.edge_cert d P Q (l/(1-l)) ρ Z hd' hP0 hQ hL he.2 hρ'
    · have ha : A = (α,0) := ite_eq_right he
      have hb : B = (0,β) := ite_eq_right he
      rw [ha,hb,show edge = False from propext (iff_false_intro he)]
      have hbd : ρ*Q < P+(h:ℝ) ∨ (ρ*Q=P+(h:ℝ) ∧ 0 < P) := by
        by_cases hzero : h=0
        · have hge : ρ ≤ P/Q := le_of_not_gt (fun hlt => he ⟨hzero,hlt⟩)
          have hle := (le_div_iff₀ hQ).mp hge
          rw [hzero,Nat.cast_zero,add_zero]
          rcases hle.eq_or_lt with e|e
          · exact Or.inr ⟨e,by unfold P; exact_mod_cast hp hzero⟩
          · exact Or.inl e
        · have hle : Q ≤ P+(h:ℝ) := by unfold P Q; exact_mod_cast (by omega : q ≤ p+h)
          exact Or.inl ((mul_lt_of_lt_one_left hQ hρ').trans_le hle)
      exact RowCost.regular d h P Q (l/(1-l)) ρ (by exact_mod_cast hd0)
        (by positivity) hP hQ (by unfold P Q; exact_mod_cast hpq) hL hρ hρ'
        (by unfold P; exact_mod_cast hph) hbd
  have hy : Y = RowCost.design d p q A B Z := by
    funext i
    by_cases hi : i.val < p
    · simp [Y,RowCost.design,RowCost.pick,RowCost.tag,hi]
    · by_cases hj : i.val < p+q <;> simp [Y,RowCost.design,RowCost.pick,RowCost.tag,hi,hj]
  change RowCost.conclusion h l ρ edge (RowCost.rowX l Y) (RowCost.rowY l Y)
  rw [hy]
  exact RowCost.result l hl hl1 hsum hd0 hqp (fun he => hp he.1) hc
