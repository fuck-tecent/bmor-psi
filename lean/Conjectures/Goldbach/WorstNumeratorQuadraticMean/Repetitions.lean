import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Independent
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Dependent
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Complete
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Records

/-! Repeated fine-cell records. A pair of rows is charged to the independent
case whenever its whole list has two directions, even if some records in
that pair happen to use collinear labels. -/

namespace Worst23
open Finset WnqmGoldbach19.Sample Complete
open scoped Classical
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def encode (D : ℕ) (x : (AddCircle (1:ℝ))) : Records.Record → GridRecord
  | (s,t,u,a,b,f) => (cell D (s • x),cell D (t • x),cell D (u • x),a,b,f)

noncomputable def row (θ : ℕ → (AddCircle (1:ℝ))) (S T : Finset ℕ) (D H j i : ℕ) :=
  (Records.band (Dyad.marks θ S D T i) stretch H j).image (encode D (θ i))

variable {N A B D H j i r : ℕ} {X K V : ℝ} {Q S T I : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))}

theorem row_mem {w : GridRecord} (hw : w ∈ row θ S T D H j i) :
    ∃ s ∈ S, ∃ t ∈ S, ∃ u ∈ S, ∃ a ∈ Icc 1 H, ∃ b ∈ Icc 1 H, ∃ f ∈ Icc 1 (stretch*H),
      s.gcd u < 2*2^j ∧ a*s = b*t + f*u ∧
      w = (cell D (s • θ i),cell D (t • θ i),cell D (u • θ i),a,b,f) := by
  obtain ⟨⟨s,t,u,a,b,f⟩,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨hm,_,hg⟩ := mem_filter.mp hp
  obtain ⟨⟨hs,ht,hu,ha,hb,hf⟩,he⟩ := Records.mem_records.mp hm
  exact ⟨s,(mem_filter.mp hs).1,t,(mem_filter.mp ht).1,u,(mem_filter.mp hu).1,
    a,ha,b,hb,f,hf,hg,he,rfl⟩

theorem row_valid (hd : 0 < D) {w : GridRecord} (hw : w ∈ row θ S T D H j i) :
    Valid D (stretch*H) T w := by
  obtain ⟨⟨s,t,u,a,b,f⟩,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨hs,ht,hu,ha,hb,hf⟩,he⟩ := Records.mem_records.mp (mem_filter.mp hp).1
  have hsub : Icc 1 H ⊆ Icc 1 (stretch*H) := Icc_subset_Icc le_rfl
    (Nat.le_mul_of_pos_left H (by unfold stretch; positivity))
  exact valid_of_eq hd (θ i) (mem_filter.mp hs).2 (mem_filter.mp ht).2
    (mem_filter.mp hu).2 (hsub ha) (hsub hb) hf he

theorem Table.row_card (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) (hi : i ∈ Q) :
    (row θ S T D H j i).card = (Records.band (Dyad.marks θ S D T i) stretch H j).card := by
  have hin := h.row_inj rd he i hi
  apply card_image_of_injOn
  rintro ⟨s,t,u,a,b,f⟩ hp ⟨s',t',u',a',b',f'⟩ hp' heq
  obtain ⟨hs,ht,hu,_⟩ := (Records.mem_records.mp (mem_filter.mp hp).1).1
  obtain ⟨hs',ht',hu',_⟩ := (Records.mem_records.mp (mem_filter.mp hp').1).1
  simp only [encode,Prod.mk.injEq] at heq
  exact Prod.ext (hin (mem_filter.mp hs).1 (mem_filter.mp hs').1 heq.1)
    (Prod.ext (hin (mem_filter.mp ht).1 (mem_filter.mp ht').1 heq.2.1)
      (Prod.ext (hin (mem_filter.mp hu).1 (mem_filter.mp hu').1 heq.2.2.1)
        (by simpa only [Prod.mk.injEq] using heq.2.2.2)))

/-- A code shared by two rows has a pair of witnesses at positions 1 and
3. Its second label divides the positive difference of the two products. -/
private theorem inter_count (hs : ∀ s ∈ S, 0 < s) {τ : ℕ}
    (htau : ∀ a ∈ Icc 1 H, ∀ s ∈ S, ∀ u ≤ a*s, u.divisors.card ≤ τ) :
    (row θ S T D H j i ∩ row θ S T D H j r).card ≤
      (common S D (θ i) (θ r)).card^2 * H * (stretch*H) * τ := by
  let P := common S D (θ i) (θ r)
  let E := P ×ˢ P ×ˢ Icc 1 H ×ˢ Icc 1 (stretch*H)
  let val (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ) :=
    p.2.2.1*p.1.1 - p.2.2.2*p.2.1.1
  let W := E.sigma fun p => (val p).divisors
  have hW : W.card ≤ E.card * τ := by
    rw [show W = E.sigma (fun p => (val p).divisors) from rfl,card_sigma]
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,ht⟩ := mem_product.mp hp
    exact htau _ (mem_product.mp (mem_product.mp ht).2).1 _
      (mem_product.mp (mem_filter.mp hp).1).1 _ (Nat.sub_le ..)
  let decode (p : (k : (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ) × ℕ) :=
    encode D (θ i) (p.1.1.1,p.2,p.1.2.1.1,p.1.2.2.1,val p.1 / p.2,p.1.2.2.2)
  have hsur : (row θ S T D H j i ∩ row θ S T D H j r) ⊆ W.image decode := by
    intro w hw
    obtain ⟨h1,h2⟩ := mem_inter.mp hw
    obtain ⟨s,hs',t,ht,u,hu,a,ha,b,hb,f,hf,_,hz,hw⟩ := row_mem h1
    obtain ⟨s',hss,_,_,u',hu',_,_,_,_,_,_,_,_,hw'⟩ := row_mem h2
    have hh := hw.symm.trans hw'
    simp only [Prod.mk.injEq] at hh
    let p := ((s,s'),(u,u'),a,f)
    have hp : p ∈ E := mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs',hss⟩,hh.1⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu,hu'⟩,hh.2.2.1⟩,mem_product.mpr ⟨ha,hf⟩⟩⟩
    have hval : val p = b*t := by change a*s-f*u = b*t; omega
    have ht0 := hs t ht
    have hd : t ∈ (val p).divisors := by
      rw [hval]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos (mem_Icc.mp hb).1 ht0).ne'⟩
    refine mem_image.mpr ⟨⟨p,t⟩,mem_sigma.mpr ⟨hp,hd⟩,?_⟩
    change encode D (θ i) (s,t,u,a,val p / t,f) = w
    rw [hval,Nat.mul_div_cancel _ ht0,hw]
    rfl
  apply (card_le_card hsur).trans
  apply card_image_le.trans
  apply hW.trans_eq
  simp only [E,P,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  ring


private theorem inter_swap {α : Type} [DecidableEq α] (I : Finset ℕ)
    (R : Finset α) (U : ℕ → Finset α) :
    (∑ r ∈ I, ((R ∩ U r).card:ℝ)) =
      ∑ u ∈ R, ((I.filter fun r => u ∈ U r).card:ℝ) := by
  simp only [← filter_mem_eq_inter,natCast_card_filter]
  exact sum_comm

theorem intersection_cs {α : Type} [DecidableEq α] (I : Finset ℕ) (U : ℕ → Finset α) :
    (∑ i ∈ I, ((U i).card:ℝ))^2 ≤ ((I.biUnion U).card:ℝ) *
      ∑ i ∈ I, ∑ r ∈ I, ((U i ∩ U r).card:ℝ) := by
  let W := I.biUnion U
  let g (a : α) := ((I.filter fun i => a ∈ U i).card:ℝ)
  have hsum (f : α → ℝ) : (∑ i ∈ I, ∑ a ∈ U i, f a) = ∑ a ∈ W, g a * f a := by
    simp only [g,natCast_card_filter,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm (s:=W)]
    exact sum_congr rfl fun i hi => by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (subset_biUnion_of_mem U hi)]
  have h1 := hsum (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h1
  rw [h1]
  apply sq_sum_le_card_mul_sum_sq.trans
  apply le_of_eq
  congr 1
  simp_rw [sq,← hsum g,inter_swap I _ U]
  rfl

set_option maxRecDepth 4096 in
theorem Table.parallel_cost (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) {T : Finset ℕ} {H j : ℕ} {w : GridRecord}
    (hw : w ∈ row θ S T D H j i) (hu : I ⊆ Q)
    (hp : ∀ r ∈ I, ¬twoDirections (common S D (θ i) (θ r))) :
    ((I.filter fun r => w ∈ row θ S T D H j r).card:ℝ) ≤
      K^5 * (2:ℝ)^j * X^2 / (A*B) := by
  obtain ⟨a,rfl,ha⟩ := rd.rational
  obtain ⟨s,hs,_,_,u,hu',_,_,_,_,_,_,hg,_,hw'⟩ := row_mem hw
  have hA := h.ap
  have hB := h.bp
  have hD : 0 < D := by omega
  have hsmall : (s:ℝ) + u < D := by
    have hs' := (Nat.cast_le.mpr (h.labels _ hs).2).trans_lt (h.tiny rd.toBudget)
    have hu'' := (Nat.cast_le.mpr (h.labels _ hu').2).trans_lt (h.tiny rd.toBudget)
    linarith only [hs',hu'',h.sizes.2.1,show (B:ℝ) ≤ D by exact_mod_cast (by omega : B ≤ D)]
  let J := I.filter fun r => w ∈ row (ratPoint id a) S T D H j r
  have hj (r) (hr : r ∈ J) : 0 < r ∧ (r:ℝ) ≤ X ∧ (a r).Coprime r := by
    have hr' := hu (mem_filter.mp hr).1
    exact ⟨(rd.band hr').1,(rd.orders _ hr').2.2,(ha _ hr').2⟩
  have hpart (r) (hr : r ∈ J) :
      Dependent.Partner A stretch D (a i / (i:ℝ)) (a r / (r:ℝ)) s u := by
    obtain ⟨hr0,hr1⟩ := mem_filter.mp hr
    obtain ⟨s',hs',_,_,u',hu'',_,_,_,_,_,_,_,_,hw''⟩ := row_mem hr1
    have heq := hw'.symm.trans hw''
    simp only [Prod.mk.injEq] at heq
    have hdet : s*u' = u*s' := by
      by_contra hne
      rw [mul_comm u] at hne
      exact hp r hr0 ⟨(s,s'),mem_filter.mpr ⟨mem_product.mpr ⟨hs,hs'⟩,heq.1⟩,
        (u,u'),mem_filter.mpr ⟨mem_product.mpr ⟨hu',hu''⟩,heq.2.2.1⟩,hne⟩
    exact Dependent.Partner.of_det hsmall (mem_Icc.mpr (h.labels s' hs'))
      (mem_Icc.mpr (h.labels u' hu'')) hdet (lift_cells hD heq.1) (lift_cells hD heq.2.2.1)
  have hd : 0 < (D:ℝ) := by positivity
  have hl := Dependent.fibre (a:=a) (q:=i) hA hd (h.labels _ hs).1 rd.xp hj hpart
  apply hl.trans
  have hh : (s.gcd u:ℝ) ≤ 2*2^j := by exact_mod_cast hg.le
  have hk := rd.kp
  have h2 : 1 ≤ K := by linarith only [rd.k2]
  have hb : (B:ℝ) ≤ D := by exact_mod_cast (by omega : B ≤ D)
  have hconst : 8*(stretch:ℝ)+8 ≤ K^5 := by
    apply le_trans _ (le_self_pow₀ h2 (by decide : 5 ≠ 0))
    apply le_trans _ rd.big
    unfold stretch
    push_cast
    norm_num
  apply (add_le_add (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg stretch))
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg X))
      (by positivity : 0 < (A:ℝ)*B) (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg A)))).trans
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (2:ℝ)^j*X^2),
    mul_le_mul_of_nonneg_left h.broad.rect (by positivity : 0 ≤ (stretch:ℝ)*(2*2^j))]


noncomputable def raw (I : Finset ℕ) (U : ℕ → Finset GridRecord) := ∑ i ∈ I, (U i).card

private theorem independent_sum (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) {τ : ℕ} (hkτ : (τ:ℝ) ≤ K)
    (htau : ∀ a ∈ Icc 1 H, ∀ s ∈ S, ∀ u ≤ a*s, u.divisors.card ≤ τ)
    (hi : i ∈ Q) (hu : I ⊆ Q) (hp : ∀ r ∈ I, twoDirections (common S D (θ i) (θ r))) :
    let z := X*A/B
    (∑ r ∈ I, ((row θ S T D H j i ∩ row θ S T D H j r).card:ℝ)) ≤
      K^16 * (H:ℝ)^2 * X^(1/6:ℝ) * (z^3+z^2) := by
  intro z
  let g (r : ℕ) := (richSize (common S D (θ i) (θ r)):ℝ)^2
  have ht (r) (hr : r ∈ I) : ((row θ S T D H j i ∩ row θ S T D H j r).card:ℝ) ≤
      g r * (H*(stretch*H)*(τ:ℝ)) := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (inter_count (fun s hs => h.ap.trans_le (h.labels _ hs).1)
      htau)).trans_eq
    simp only [g,richSize,ite_eq_left (hp _ hr),Nat.cast_mul,Nat.cast_pow]
    ring
  have hk := rd.kp
  have hx := rd.xp
  have hh : 1 ≤ K := by linarith only [rd.k2]
  have hconst : (stretch:ℝ)*τ ≤ K^10 := by
    apply (mul_le_mul rd.const_le hkτ (Nat.cast_nonneg _) hk.le).trans
    rw [← sq]
    exact pow_le_pow_right₀ hh (by norm_num)
  have hz : 0 ≤ z := by unfold z; positivity
  have hsum : (∑ r ∈ I, g r) ≤ K^6 * X^(1/6:ℝ)*(z^3+z^2) :=
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans (h.rich_sum rd he hi)
  apply (sum_le_sum ht).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ H*(stretch*H)*(τ:ℝ))).trans
  linarith only [mul_le_mul_of_nonneg_right hconst
    (by positivity : 0 ≤ K^6*(H:ℝ)^2*X^(1/6:ℝ)*(z^3+z^2))]

set_option maxRecDepth 4096 in
theorem Table.repeats (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) {τ : ℕ} (hkτ : (τ:ℝ) ≤ K)
    (htau : ∀ a ∈ Icc 1 H, ∀ s ∈ S, ∀ u ≤ a*s, u.divisors.card ≤ τ)
    (hu : I ⊆ Q) :
    let U := row θ S T D H j
    let z := X*A/B
    ((raw I U:ℝ)^2) ≤ ((I.biUnion U).card:ℝ) *
      (K^5*(raw I U:ℝ)*2^j*X^2/(A*B) + K^16*I.card*(H:ℝ)^2*X^(1/6:ℝ)*(z^3+z^2)) := by
  intro U z
  have hx := rd.xp
  have hk := rd.kp
  let F := K^5 * (2:ℝ)^j * X^2 / (A*B)
  let G := K^16 * (H:ℝ)^2 * X^(1/6:ℝ) * (z^3+z^2)
  have hrow (i) (hi : i ∈ I) : (∑ r ∈ I, ((U i ∩ U r).card:ℝ)) ≤ (U i).card * F + G := by
    let p (r : ℕ) := ¬twoDirections (common S D (θ i) (θ r))
    rw [← sum_filter_add_sum_filter_not I p]
    apply add_le_add
    · rw [inter_swap (I.filter p) (U i) U,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun w hw => ?_
      simpa only [U,F,Nat.cast_mul] using h.parallel_cost (i:=i) (T:=T) (H:=H) (j:=j) (w:=w) (I:=I.filter p)
        rd he hw ((filter_subset p I).trans hu) (fun r hr => (mem_filter.mp hr).2)
    · exact independent_sum (T:=T) (j:=j) (I:=I.filter (fun r => ¬p r)) h rd he hkτ htau
        (hu hi) ((filter_subset _ I).trans hu)
        (fun r hr => not_not.mp (mem_filter.mp hr).2)
  rw [raw, Nat.cast_sum]
  apply (intersection_cs I U).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (sum_le_sum hrow).trans_eq
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  unfold F G
  ring


end Worst23
