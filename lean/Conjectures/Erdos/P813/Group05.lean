import Conjectures.Erdos.P813.Group04

section
/- Cartesian-product weight estimates. -/
namespace PL567.Geo
open Finset
open scoped Classical
noncomputable section

abbrev Ax := Fin 24

def err (q : ℕ) (a : ℝ) :=
  (q:ℝ)^3 * a^2 + 8*(q:ℝ)^((8:ℝ)/3) + 96*(q:ℝ)^((3:ℝ)-1/6000000)*a

def total (q : ℕ) (a : ℝ) := err q a + (q:ℝ)^3*a

def lineCap (q : ℕ) := 16 * (q:ℝ)^((2:ℝ)+1/3000000)

theorem err_nonneg (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ err q a := by
  unfold err
  positivity

theorem total_nonneg (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ total q a := by
  unfold total err
  positivity

variable {K U : Type} [Field K] [CharP K 2]
variable {β : K} {T : Finset U} {x : U → Ax → Cell K} {act : U → Ax → Dir K → Prop}
variable {e q h : ℕ} {A a B : ℝ}

def TupleBound (T : Finset U) (x : U → Ax → Cell K) (act : U → Ax → Dir K → Prop)
    (A a : ℝ) : Prop :=
  ∀ (p : Ax → Cell K) (D : Ax → Finset (Dir K)), (∀ i, (D i).card ≤ 2) →
    ((T.filter fun u => x u = p ∧ ∀ i, ∀ d ∈ D i, act u i d).card : ℝ) ≤
      A*a^(∑ i, (D i).card)

def LineBound (β : K) (T : Finset U) (x : U → Ax → Cell K) (act : U → Ax → Dir K → Prop)
    (B : ℝ) : Prop :=
  ∀ (anchor : Ax → Cell K) (d : Ax → Dir K),
    ((T.filter fun u => ∀ i, trace β (d i) (x u i) 0 = anchor i ∧ act u i (d i)).card:ℝ) ≤ B

private theorem partition {ι : Type} [DecidableEq ι] (T : Finset U) (f : U → ι)
    (J : Finset ι) (g : ι → ℝ) (hf : ∀ u ∈ T, f u ∈ J)
    (hg : ∀ i ∈ J, ((T.filter (fun u => f u = i)).card : ℝ) ≤ g i) :
    (T.card:ℝ) ≤ ∑ i ∈ J, g i := by
  have h := sum_le_sum hg
  rw [←Nat.cast_sum, sum_card_fiberwise_eq_card_filter,filter_true_of_mem hf] at h
  exact h

private theorem axis_all (T : Finset U) (good : U → Ax → Prop)
    (M : ℝ) (h : ∀ i, ∀ Y ⊆ T, (∀ u ∈ Y, ¬ good u i) → (Y.card : ℝ) ≤ M) :
    ∃ Y ⊆ T, (∀ u ∈ Y, ∀ i, good u i) ∧ (T.card : ℝ) ≤ 24*M + (Y.card:ℝ) := by
  let bad := fun u i => ¬ good u i
  let Z := T.filter (fun u => ∃ i, bad u i)
  let Y := T.filter (fun u => ¬∃ i, bad u i)
  let C := fun i => T.filter fun u => ¬good u i
  have hs : Z ⊆ univ.biUnion C := by
    intro u hu
    obtain ⟨hu',i,hi⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hu',hi⟩⟩
  have hi : (Z.card : ℝ) ≤ 24*M := by
    apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
    rw [Nat.cast_sum]
    have ht := sum_le_card_nsmul univ (fun i => ((C i).card : ℝ)) M
      (fun i _ => h i (C i) (filter_subset _ _) (fun _ hu => (mem_filter.mp hu).2))
    simpa only [nsmul_eq_mul, card_univ, Ax,Fintype.card_fin,Nat.cast_ofNat] using ht
  refine ⟨Y,filter_subset _ _,fun u hu i =>
    Classical.byContradiction fun he => (mem_filter.mp hu).2 ⟨i,he⟩,?_⟩
  have hc : Z.card + Y.card = T.card := card_filter_add_card_filter_not _
  rw [←hc,Nat.cast_add]
  exact add_le_add_left hi _

omit [CharP K 2] in
private theorem tuple_restrict (Y : Finset U) (hy : Y ⊆ T) (D : Ax → Cell K → Finset (Dir K))
    (hs : ∀ u ∈ Y, ∀ i, ∀ d ∈ D i (x u i), act u i d)
    (ht : TupleBound T x act A a) (p : Ax → Cell K) (hd : ∀ i, (D i (p i)).card ≤ 2) :
    ((Y.filter fun u => x u = p).card : ℝ) ≤ A * ∏ i, a^(D i (p i)).card := by
  rw [prod_pow_eq_pow_sum]
  apply le_trans _ (ht p (fun i => D i (p i)) hd)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨huY,he⟩ := mem_filter.mp hu
  apply mem_filter.mpr
  refine ⟨hy huY,he,?_⟩
  rw [← he]
  exact hs u huY

private theorem product_bound {ι : Type} (S : Ax → Finset ι)
    (w : Ax → ι → ℝ) (k : Ax) (hw : ∀ i p, 0 ≤ w i p)
    {M E : ℝ}
    (hf : ∀ i, i ≠ k → ∑ p ∈ S i, w i p ≤ M)
    (he : ∑ p ∈ S k, w k p ≤ E) :
    ∑ p ∈ Fintype.piFinset S, ∏ i, w i (p i) ≤ E*M^23 := by
  rw [←prod_univ_sum S w,←mul_prod_erase _ _ (mem_univ k)]
  have he' : 0 ≤ E := le_trans (sum_nonneg fun p _ => hw k p) he
  apply mul_le_mul he _ (prod_nonneg fun i _ => sum_nonneg fun p _ => hw i p) he'
  have hp := prod_le_prod₀ (s := (univ : Finset Ax).erase k) (g := fun _ => M)
    (f := fun i => ∑ p ∈ S i, w i p)
    (fun i _ => sum_nonneg fun p _ => hw i p) (fun i hi => hf i (mem_erase.mp hi).1)
  rw [prod_const,card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin] at hp
  exact hp

variable [Fintype K]

omit [CharP K 2] in
theorem tuple_bound (S : Ax → Finset (Cell K)) (k : Ax) (Y : Finset U)
    (hy : Y ⊆ T) (hs : ∀ u ∈ Y, ∀ i, Pass β (S i) (x u i) (act u i))
    (hp : ∀ u ∈ Y, x u k ∈ poor β (S k) e)
    (ht : TupleBound T x act A a) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hf : ∀ i, ∑ p ∈ S i, a^(pick β (S i) p).card ≤ total q a)
    (he : ∑ p ∈ poor β (S k) e, a^(pick β (S k) p).card ≤ err q a) :
    (Y.card:ℝ) ≤ A*(err q a*(total q a)^23) := by
  let D := fun i => pick β (S i)
  let W := fun i p => a^(D i p).card
  let R := fun i => if i = k then poor β (S k) e else S i
  have hcell (u : U) (hu : u ∈ Y) : x u ∈ Fintype.piFinset R := by
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simpa [R] using hp u hu
    · simpa [R,hi] using (hs u hu i).1
  have hterm (p : Ax → Cell K) (_ : p ∈ Fintype.piFinset R) :
      ((Y.filter fun u => x u = p).card : ℝ) ≤ A * ∏ i, W i (p i) := by
    exact tuple_restrict Y hy D (fun u hu i => (hs u hu i).2) ht p (fun _ => pick_card _ _ _)
  apply (partition Y x (Fintype.piFinset R) (fun p => A * ∏ i, W i (p i)) hcell hterm).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA
  apply product_bound R W k (fun i p => pow_nonneg ha _)
  · intro i hi
    simpa only [R,ite_eq_right hi] using hf i
  · simpa only [R,ite_eq_left rfl] using he

omit [CharP K 2] in
theorem lines_bound (S : Ax → Finset (Cell K)) (Y : Finset U)
    (hy : Y ⊆ T) (hs : ∀ u ∈ Y, ∀ i, Pass β (S i) (x u i) (act u i))
    (hp : ∀ u ∈ Y, ∀ i, x u i ∉ poor β (S i) e)
    (ht : LineBound β T x act B) (hB : 0 ≤ B)
    (hl : ∀ i, ((longLines β (S i) e).card:ℝ) ≤ lineCap q) :
    (Y.card:ℝ) ≤ (lineCap q)^24 * B := by
  let R := fun i => longLines β (S i) e
  let f := fun u i => key β (S i) (x u i)
  have hcell (u : U) (hu : u ∈ Y) : f u ∈ Fintype.piFinset R := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact (rich (hs u hu i).1 (hp u hu i)).1
  have hterm (p : Ax → Line K) (_ : p ∈ Fintype.piFinset R) :
      ((Y.filter fun u => f u = p).card : ℝ) ≤ B := by
    apply le_trans _ (ht (fun i => (p i).1) (fun i => (p i).2))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨huY,he⟩ := mem_filter.mp hu
    subst p
    exact mem_filter.mpr ⟨hy huY,fun i =>
      ⟨rfl,(hs u huY i).2 _ (rich (hs u huY i).1 (hp u huY i)).2⟩⟩
  apply (partition Y f (Fintype.piFinset R) (fun _ => B) hcell hterm).trans
  rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_right _ hB
  have h := prod_le_prod₀ (s := (univ : Finset Ax)) (g := fun _ => lineCap q)
    (f := fun i => ((R i).card:ℝ)) (fun _ _ => Nat.cast_nonneg _) (fun i _ => hl i)
  rw [prod_const,card_univ,Fintype.card_fin] at h
  exact h

/-- Finite deterministic count before asymptotic simplification. -/
theorem count (hg : Good β) (card : Fintype.card K = 2^e) (hq : q = 2^e)
    (hnz : ∀ u ∈ T, ∀ i, x u i 3 ≠ 0)
    (hm : ∀ i, Meet β h T (fun u => x u i) (fun u => act u i))
    (ht : TupleBound T x act A a) (hl : LineBound β T x act B)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    (T.card:ℝ) ≤ 24*((q:ℝ)^4 * (2*(h:ℝ))) +
      (24 * (A * (err q a * (total q a)^23)) + (lineCap q)^24 * B) := by
  let S := fun i => large T (fun u => x u i) h

  obtain ⟨Y,hy,hs,hloss⟩ := axis_all T (fun u i => Pass β (S i) (x u i) (act u i))
    ((q:ℝ)^4 * (2*(h:ℝ))) (by
      intro i Z hz hfail
      have hsub : Z ⊆ T.filter (fun u => ¬Pass β (S i) (x u i) (act u i)) :=
        fun _ hu => mem_filter.mpr ⟨hz hu,hfail _ hu⟩
      have h₀ := loss hg (fun u hu => hnz u hu i) (hm i) (card.trans hq.symm)
      exact_mod_cast ((card_le_card hsub).trans h₀))
  apply hloss.trans
  apply add_le_add le_rfl
  obtain ⟨Z,hz,hr,hbad⟩ := axis_all Y (fun u i => x u i ∉ poor β (S i) e)
    (A * (err q a * (total q a)^23)) (by
      intro i V hv hp
      exact tuple_bound S i V (hv.trans hy) (fun u hu => hs u (hv hu))
        (fun _ hu => not_not.mp (hp _ hu)) ht hA ha
        (fun k => full_weight hg (fun u hu => hnz u hu k) (hm k) card hq ha)
        (poor_weight hg (fun u hu => hnz u hu i) (hm i) card hq ha))
  exact hbad.trans (add_le_add le_rfl (lines_bound S Z (hz.trans hy)
    (fun u hu => hs u (hz hu)) hr hl hB
    (fun k => long_lines hg (fun u hu => hnz u hu k) (hm k) card hq)))

end
end PL567.Geo
end

section
/- Final asymptotic estimates for a fixed positive density. -/
namespace PL567.Geo
open Finset Filter Scale
open scoped Classical Topology
noncomputable section

def decay : ℝ := 1/15000000
def rate : ℝ := (3:ℝ) - a
def expo : ℝ := (336:ℝ) - eta
def coeff (C : ℝ) := 48 + (24*(C*(105*106^23)) + 16^24*C)

variable {q : ℕ}

theorem err_upper (hq : 1 ≤ q) :
    err q (activation q) ≤ 105*(q:ℝ)^(rate-1/6000000) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₂ : (q:ℝ)^3 * activation q ^ 2 ≤ (q:ℝ)^(rate-1/6000000) := by
    rw [activation,←Real.rpow_mul_natCast hp.le,mul_comm ((q:ℝ)^3),←Real.rpow_add_natCast hp.ne']
    apply Real.rpow_le_rpow_of_exponent_le h1
    norm_num [rate,a,gamma,eta]
  have h₀ : (q:ℝ)^((8:ℝ)/3) ≤ (q:ℝ)^(rate-1/6000000) := by
    apply Real.rpow_le_rpow_of_exponent_le h1
    norm_num [rate,a,gamma,eta]
  have h₁ : (q:ℝ)^((3:ℝ)-1/6000000)*activation q = (q:ℝ)^(rate-1/6000000) := by
    rw [activation,← Real.rpow_add hp]
    unfold rate
    congr 1
    ring
  unfold err
  rw [mul_assoc 96,h₁]
  linarith only [h₂,h₀]

theorem total_upper (hq : 1 ≤ q) :
    total q (activation q) ≤ 106*(q:ℝ)^rate := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₂ : (q:ℝ)^3 * activation q = (q:ℝ)^rate := by
    rw [activation,mul_comm ((q:ℝ)^3),←Real.rpow_add_natCast hp.ne']
    simp [rate,sub_eq_add_neg,add_comm]
  have h₁ : (q:ℝ)^(rate-1/6000000) ≤ (q:ℝ)^rate :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  unfold total
  rw [h₂]
  linarith only [h₁,err_upper hq]

theorem loss_upper (hq : 1 ≤ q) :
    24*((q:ℝ)^4 * (2*(h q:ℝ))) ≤ 48 * ((t q:ℝ) * (q:ℝ)^(-decay)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₁ : (h q:ℝ) ≤ (t q:ℝ)/(q:ℝ)^5 := Nat.floor_le (by positivity)
  calc
    _ ≤ 24*((q:ℝ)^4 * (2*((t q:ℝ)/(q:ℝ)^5))) := by gcongr
    _ = 48 * ((t q:ℝ) * (q:ℝ)^(-(1:ℝ))) := by
      rw [Real.rpow_neg hp.le,Real.rpow_one]
      field_simp
      <;> ring
    _ ≤ _ := by
      gcongr
      norm_num [decay]

theorem small_upper (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    24 * (C*d q / (b q : ℝ) * (err q (activation q) * total q (activation q)^23)) ≤
      24*(C*(105*106^23)) * ((t q:ℝ)*(q:ℝ)^(-decay)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hpos : 0 ≤ activation q := Real.rpow_nonneg hp.le _
  have ht := total_nonneg q hpos
  have he := err_nonneg q hpos
  have hA : C*d q / (b q : ℝ) = C*(q:ℝ)^((2881:ℝ)/10-24) := by
    rw [d,b,Nat.cast_pow,mul_div_assoc,←Real.rpow_sub_natCast hp.ne']
    norm_num
  rw [hA]
  calc
    _ ≤ 24*(C*(q:ℝ)^((2881:ℝ)/10-24) *
        (105*(q:ℝ)^(rate-1/6000000)*(106*(q:ℝ)^rate)^23)) := by
      gcongr
      · exact err_upper hq
      · exact total_upper hq
    _ = 24*(C*(105*106^23)) * ((q:ℝ)^((2881:ℝ)/10-24) * (q:ℝ)^(rate-1/6000000)
        * ((q:ℝ)^rate)^23) := by ring
    _ = 24*(C*(105*106^23)) * (x q*(q:ℝ)^(-decay)) := by
      unfold x
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
      congr 2
      norm_num [rate,a,gamma,eta,decay]
    _ ≤ _ := by gcongr; exact x_le q

theorem long_upper (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    (lineCap q)^24 * (C*(activation q)^24*d q*(q:ℝ)^((-1:ℝ)/72000)) ≤
      16^24*C * ((t q:ℝ)*(q:ℝ)^(-decay)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let r : ℝ := (2+1/3000000)*24 + -a*24 + 2881/10 + -1/72000
  have hr : r ≤ (336 - eta) + -decay := by norm_num [r,a,gamma,eta,decay]
  calc
    _ = 16^24*C * (((q:ℝ)^((2:ℝ)+1/3000000))^24 * ((q:ℝ)^(-a))^24 *
        (q:ℝ)^((2881:ℝ)/10) * (q:ℝ)^((-1:ℝ)/72000)) := by
      unfold lineCap activation d
      ring
    _ = 16^24*C * (q:ℝ)^r := by
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,
          ←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
      norm_num [r]
    _ ≤ 16^24*C * (q:ℝ)^((336 - eta) + -decay) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hr) (by positivity)
    _ ≤ _ := by
      rw [Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (x_le q) (by positivity)) (by positivity)

theorem numeric (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    24*((q:ℝ)^4 * (2*(h q:ℝ))) +
      (24 * (C*d q / (b q : ℝ) * (err q (activation q) * total q (activation q)^23)) +
      (lineCap q)^24 * (C*(activation q)^24*d q*(q:ℝ)^((-1:ℝ)/72000))) ≤
       coeff C * (q:ℝ)^(-decay) * (t q:ℝ) := by
  apply le_trans (add_le_add (loss_upper hq) (add_le_add (small_upper hq hC) (long_upper hq hC)))
  unfold coeff
  exact le_of_eq (by ring)

theorem sparse (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ (e : ℕ), q = 2^e →
      ∀ {K : Type} [Field K] [CharP K 2] [Fintype K], Fintype.card K = q →
      ∀ {β : K}, Good β → ∀ {U : Type} (T : Finset U) (x : U → Ax → Cell K)
      (act : U → Ax → Dir K → Prop),
      (∀ u ∈ T, ∀ i, x u i 3 ≠ 0) →
      (∀ i, Meet β (h q) T (fun u => x u i) (fun u => act u i)) →
      TupleBound T x act (C*d q/(b q:ℝ)) (activation q) →
      LineBound β T x act (C*(activation q)^24*d q*(q:ℝ)^((-1:ℝ)/72000)) →
      (T.card:ℝ) < ε*(t q : ℝ) := by
  have hlim : Tendsto (fun q : ℕ => (q:ℝ)^(-decay)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [decay] : 0 < decay)).comp tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun q : ℕ => coeff C * (q:ℝ)^(-decay)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (coeff C)
  filter_upwards [eventually_ge_atTop 1,hlim'.eventually (gt_mem_nhds hε)] with q hq hsmall
  intro e he K _ _ _ hK β hg U T x act hnz hm ht hl
  have htq : 0 < (t q:ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (show 0 < q from hq) : (0:ℝ) < q)
      ((x_ge_q hq).trans (x_le q))
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hsmall htq)
  apply le_trans _ (numeric hq hC)
  apply count hg (hK.trans he) he hnz hm ht hl <;> simp only [d,b,activation] <;> positivity

end
end PL567.Geo
end

section
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section
variable {K I S V : Type} [Field K] {β : K}
    {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}

/-- A chart records the block carrying the ordered label pair (z,x). -/
def chart (A : I → S ↪ V) (z x : V) (b : I × S × S) : Prop :=
  A b.1 b.2.1 = z ∧ A b.1 b.2.2 = x

def coord (A : I → S ↪ V) (η : I → Draw S K) (z : V) (x : V × Addr K) :
    Fin 24 → Geo.Cell K :=
  if h : ∃ b, chart A z x.1 b then
    let b := h.choose
    rel (η b.1) b.2.1 b.2.2 x.2
  else 0

def useDir (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (x : V × Addr K) :
    Fin 24 → Geo.Dir K → Prop :=
  if h : ∃ b, chart A z x.1 b then
    let b := h.choose
    act β (η b.1) b.2.1 b.2.2 x.2
  else fun _ _ => False

theorem chart_unique (hA : Clean A) {z x : V} (hne : z ≠ x) {b c : I × S × S}
    (h : chart A z x b) (h' : chart A z x c) : b = c := by
  obtain ⟨i,s,a⟩ := b
  obtain ⟨j,t,v⟩ := c
  change A i s = z ∧ A i a = x at h
  change A j t = z ∧ A j v = x at h'
  have hij := hA.single hne (i := i) (j := j) ⟨s,h.1⟩ ⟨a,h.2⟩ ⟨t,h'.1⟩ ⟨v,h'.2⟩
  subst j
  exact Prod.ext rfl (Prod.ext ((A i).injective (h.1.trans h'.1.symm))
    ((A i).injective (h.2.trans h'.2.symm)))

theorem chart_spec (hA : Clean A) (β : K) (η : I → Draw S K)
    {z : V} {x : V × Addr K} {i : I} {s a : S}
    (ha : s ≠ a) (hz : A i s = z) (hx : A i a = x.1) :
    coord A η z x = rel (η i) s a x.2 ∧ useDir β A η z x = act β (η i) s a x.2 := by
  have hne : z ≠ x.1 := by rw [←hz,←hx]; exact (A i).injective.ne ha
  have hh : chart A z x.1 (i,s,a) := ⟨hz,hx⟩
  have he : ∃ b, chart A z x.1 b := ⟨_,hh⟩
  rw [coord, useDir, dite_eq_left he, dite_eq_left he, chart_unique hA hne he.choose_spec hh]
  exact ⟨rfl,rfl⟩

theorem rel_hit (β : K) (ω : Draw S K) (s a : S) (l : Path K) (i : Fin 24) :
    Geo.trace β (l i).1 (rel ω s a (pointAt β ω l a) i) 0 =
      pack (pointAt β ω l s i) 0 := by
  let r := cell ω s 0 i
  have ht : (0:K) - (-r) 3 = ω.1 i s := by simp [r]
  rw [rel,cell_pointAt,sub_eq_add_neg,trace_translate,ht,same_ray,←cell_pointAt (ω:=ω),←sub_eq_add_neg]
  funext j
  fin_cases j
  · change pointAt β ω l s i 0 + ω.2.1 s i 0 - (0 + ω.2.1 s i 0) = pointAt β ω l s i 0
    simp
  · change pointAt β ω l s i 1 + ω.2.1 s i 1 - (0 + ω.2.1 s i 1) = pointAt β ω l s i 1
    simp
  · change pointAt β ω l s i 2 + ω.2.1 s i 2 - (0 + ω.2.1 s i 2) = pointAt β ω l s i 2
    simp
  · exact sub_self _

theorem act_point {ω : Draw S K} {l : Path K} (β : K) (s a : S)
    (hl : active ω l) (i : Fin 24) : act β ω s a (pointAt β ω l a) i (l i).1 := by
  rw [act,absLine_foot,cell_pointAt,foot_ray]
  exact hl i

variable [CharP K 2]
variable {hg : Geo.Good β} {hA : Clean A} {hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v}
variable {T : Finset (V × Addr K)} {z : V} {h : ℕ}

theorem edge_act {x w : V × Addr K} (hw : w.1 = z) (he : (frame β A G η hg hA hs).Link x w)
    (i : Fin 24) : ∃ d, useDir β A η z x i d ∧
      Geo.trace β d (coord A η z x i) 0 = pack (w.2 i) 0 := by
  obtain ⟨⟨j,l⟩,hl,a,s,hg',ha,hs'⟩ :=
    copyLink (clean hg hA η) (G := G) (P := allowed η) he
  have hc := chart_spec hA β η hg'.ne.symm
    (i := j) ((congrArg Prod.fst hs').trans hw) (congrArg Prod.fst ha)
  have hx : pointAt β (η j) l a = x.2 := congrArg Prod.snd ha
  have hw' : pointAt β (η j) l s = w.2 := congrArg Prod.snd hs'
  rw [hc.1,hc.2,←hx,←hw']
  exact ⟨(l i).1,act_point β s a hl i,rel_hit β _ _ _ _ _⟩

theorem meet (hm : ∀ X ⊆ T, ∀ Y ⊆ T, h ≤ X.card → h ≤ Y.card → Disjoint X Y →
    ∃ u ∈ X, ∃ v ∈ Y, (frame β A G η hg hA hs).Through z u v)
    (i : Fin 24) : Geo.Meet β h T (fun u => coord A η z u i) (fun u => useDir β A η z u i) := by
  intro X hx Y hy hX hY hd
  obtain ⟨x,hx,y,hy,w,hw,he,hf⟩ := hm X hx Y hy hX hY hd
  obtain ⟨d,hd,h₁⟩ := edge_act hw he i
  obtain ⟨f,hf,h₂⟩ := edge_act hw hf i
  exact ⟨x,hx,y,hy,d,f,hd,hf,h₁.trans h₂.symm⟩

theorem nz (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x) :
    ∀ x ∈ T, ∀ i, coord A η z x i 3 ≠ 0 := by
  intro x hx i
  obtain ⟨j,_,s,a,he,hz,hx⟩ := ht x hx
  rw [(chart_spec hA β η (x:=x) he.ne hz hx).1,rel_last]
  exact sub_ne_zero.mpr (((η j).1 i).injective.ne he.ne.symm)

def decode (ω : Draw S K) (s a : S) (p : Fin 24 → Geo.Cell K) : Addr K :=
  fun i => xyz (p i + cell ω s 0 i) - ω.2.1 a i

omit [CharP K 2] in
theorem decode_rel (ω : Draw S K) (s a : S) (u : Addr K) :
    decode ω s a (rel ω s a u) = u := by
  funext i
  rw [decode,rel,sub_add_cancel,cell,xyz_pack,add_sub_cancel_right]

variable [Fintype I] [Fintype S] {q D₀ : ℕ}

theorem tuple (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x) (hh : Stats β A (aug G) η q D₀) :
    Geo.TupleBound T (coord A η z) (useDir β A η z)
      ((2:ℝ)^32 * Scale.d q / (Scale.b q:ℝ)) (Scale.activation q) := by
  intro p P hP
  apply le_trans _ (hh.cellCap z p P hP)
  apply Nat.cast_le.mpr
  let R := fun i => univ.filter (fun s => A i s = z)
  let Y := fun i s => univ.filter fun a => (aug G).Adj s a ∧
    (∀ k, p k 3 = (η i).1 k a - (η i).1 k s) ∧ ∀ k, ∀ d ∈ P k,
      (k, absLine β (η i) s k (d,foot β d (p k))) ∈ (η i).2.2
  let H := fun i s => (Y i s).image fun a => (A i a,decode (η i) s a p)
  apply le_trans (b := (univ.biUnion fun i => (R i).biUnion (H i)).card)
  · apply card_le_card
    intro x hx
    obtain ⟨hxT,hp,hact⟩ := mem_filter.mp hx
    obtain ⟨i,_,s,a,he,hz,ha⟩ := ht x hxT
    have hc := chart_spec hA β η (x:=x) he.ne hz ha
    have hp' : p = rel (η i) s a x.2 := hp.symm.trans hc.1
    have hy : a ∈ Y i s := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,he,?_,?_⟩
      · rw [hp']
        intro k; rfl
      · rw [hp']
        rw [hc.2] at hact
        exact hact
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨s,mem_filter.mpr ⟨mem_univ _,hz⟩,mem_image.mpr
        ⟨a,hy,Prod.ext ha (by dsimp only; rw [hp',decode_rel])⟩⟩⟩
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    apply card_biUnion_le.trans
    exact sum_le_sum fun s _ => card_image_le

end
end PL567.Lift
end

section
/- Mutually transverse copies over a fixed relative product line form a
   star in the sense of Position567. -/
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section
variable {K S I V : Type} [Field K]
variable {β : K} {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}
  {q D₀ : ℕ} {z : V} {l : Path K}

def center (z : V) (l : Path K) : V × Addr K := (z,fun i => (l i).2)

theorem pack_add (v w : Space K) (t : K) : pack v 0 + pack w t = pack (v+w) t := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact zero_add t

theorem absPath_at (β : K) (ω : Draw S K) (s : S) (l : Path K) :
    pointAt β ω (absPath β ω s l) s = fun i => (l i).2 := by
  let u := fun i => (l i).2
  have he : absPath β ω s l = pathThrough β ω.1 s u (ω.2.1 s) (fun i => (l i).1) := by
    funext i
    simp only [absPath,absLine,cell,Pi.zero_apply,zero_add,pack_add,pathThrough,u]
  rw [he,pathThrough_point]

theorem rel_absPath {ω : Draw S K} {s a : S} {u : Addr K} {l : Path K} (β : K)
    (hp : ∀ i, foot β (l i).1 (rel ω s a u i) = (l i).2) :
    pointAt β ω (absPath β ω s l) a = u := by
  have he : absPath β ω s l = pathThrough β ω.1 a u (ω.2.1 a) (fun i => (l i).1) := by
    funext i
    have ht := absLine_foot β ω s a u i (l i).1
    rw [hp] at ht
    exact ht
  rw [he,pathThrough_point]

variable [Fintype S] [Fintype I]

def leaf (β : K) (A : I → S ↪ V) (η : I → Draw S K) (l : Path K) (i : I) (s : S) :=
  univ.image (atlas β A η (i,absPath β (η i) s l))

def star (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (l : Path K) :=
  univ.biUnion fun i => (univ.filter fun s => A i s = z).biUnion fun s =>
    if lineOn β (η i) s l then {leaf β A η l i s} else ∅

theorem mem_star {T : Finset (V × Addr K)} : T ∈ star β A η z l ↔
    ∃ i s, A i s = z ∧ lineOn β (η i) s l ∧ T = leaf β A η l i s := by
  simp only [star,mem_biUnion,mem_filter,mem_univ,true_and]
  apply exists_congr
  intro i
  apply exists_congr
  intro s
  by_cases h : lineOn β (η i) s l <;> simp [h]

theorem star_count (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (l : Path K) :
    (star β A η z l).card ≤ lines β A η z l := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro s _
  by_cases h : lineOn β (η i) s l <;> simp [h]

omit [Fintype I] in
theorem leaf_center {i : I} {s : S} (hs : A i s = z) :
    center z l ∈ leaf β A η l i s := by
  refine mem_image.mpr ⟨s,mem_univ _,Prod.ext hs ?_⟩
  exact absPath_at _ _ _ _

omit [Fintype I] in
theorem leaf_fiber {i : I} {s : S} (hs : A i s = z) {x : V × Addr K}
    (hx : x ∈ leaf β A η l i s) (he : x.1 = z) : x = center z l := by
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  have he' : A i a = z := (congrArg Prod.fst ha).trans he
  have hh := (A i).injective (he'.trans hs.symm)
  subst a
  exact ha.symm.trans (Prod.ext hs (absPath_at _ _ _ _))

theorem star_inter (hA : Clean A)
    {T T' : Finset (V × Addr K)} (hT : T ∈ star β A η z l)
    (hT' : T' ∈ star β A η z l) (hne : T ≠ T') {x : V × Addr K}
    (hx : x ∈ T) (hx' : x ∈ T') : x = center z l := by
  obtain ⟨i,s,hs,_,rfl⟩ := mem_star.mp hT
  obtain ⟨i',s',hs',_,rfl⟩ := mem_star.mp hT'
  apply leaf_fiber hs hx
  by_contra he
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  obtain ⟨a',_,ha'⟩ := mem_image.mp hx'
  have hi := hA.single he (i := i) (j := i') ⟨a,congrArg Prod.fst ha⟩ ⟨s,hs⟩
      ⟨a',congrArg Prod.fst ha'⟩ ⟨s',hs'⟩
  subst i'
  have hh := (A i).injective (hs.trans hs'.symm)
  subst s'
  exact hne rfl

variable [Fintype K] [Fintype V]

def stars (β : K) (A : I → S ↪ V) (η : I → Draw S K) :=
  (univ : Finset (V × Path K)).image fun p => star β A η p.1 p.2

theorem star_mem (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (l : Path K) :
    star β A η z l ∈ stars β A η := mem_image.mpr ⟨(z,l),mem_univ _,rfl⟩

theorem stars_count (β : K) (A : I → S ↪ V) (η : I → Draw S K)
    (hk : Fintype.card K = q) (hv : Fintype.card V = Scale.n q) :
    (stars β A η).card ≤ q^800 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,hv,Scale.n]
  have hpath : Fintype.card (Path K) ≤ q^120 := by
    simp only [Path,Line,Space,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_units,hk]
    apply le_trans (b := (q*q*q^3)^24)
    · exact Nat.pow_le_pow_left
        (Nat.mul_le_mul_right (q^3) (Nat.mul_le_mul_right q (Nat.sub_le _ _))) _
    · rw [←sq,←pow_add,←pow_mul]
  have hq : 0 < q := hk ▸ Fintype.card_pos
  apply (Nat.mul_le_mul_left (q^600) hpath).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right hq (by decide)

theorem stars_spec (hA : Clean A) (stats : Stats β A G η q D₀)
    (hk : Fintype.card K = q) (hv : Fintype.card V = Scale.n q) (hs : Fintype.card S = q) :
    Position.Stars (stars β A η) 16 q D₀ := by
  refine ⟨stars_count β A η hk hv,?_⟩
  intro H hH
  obtain ⟨⟨z,l⟩,_,rfl⟩ := mem_image.mp hH
  refine ⟨le_trans (Nat.cast_le.mpr (star_count β A η z l)) (stats.lineCap z l),
    center z l,?_,?_⟩
  · intro T hT
    obtain ⟨i,s,he,_,rfl⟩ := mem_star.mp hT
    exact ⟨card_image_le.trans (by rw [card_univ,hs]), leaf_center he⟩
  · exact fun _ hT _ hT' hne _ hx hx' => star_inter hA hT hT' hne hx hx'

end
end PL567.Lift
end

section
/- Counting the vertices on one relative product line, including the
   discarded copies (P. Liu §7.3). -/
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section

variable {K S I V : Type} [Field K] [CharP K 2]
variable {β : K} {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}
  {q D₀ : ℕ} {z : V} {l : Path K}
  {hg : Geo.Good β} {hA : Clean A} {hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v}
  {O : (V × Addr K) → (V × Addr K) → Prop}
  {ρ : Equiv.Perm (V × Addr K)} {T : Finset (V × Addr K)}

def retainedPath (β : K) (A : I → S ↪ V) (η : I → Draw S K)
    (O : (V × Addr K) → (V × Addr K) → Prop) (ρ : Equiv.Perm (V × Addr K))
    (j : I × Path K) : Prop :=
  allowed η j ∧ Keep (atlas β A η) (fun u v => O (ρ u) (ρ v)) j

variable [Fintype S]

structure SeedCap (G : SimpleGraph S) (q D₀ : ℕ) : Prop where
  degree : ∀ s, (univ.filter ((aug G).Adj s)).card ≤ 2*D₀
  indep : ∀ s (X : Finset S), (∀ u ∈ X, (aug G).Adj s u) →
    (∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) →
    (X.card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000)

theorem leaf_count (cap : SeedCap G q D₀)
    (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x)
    (hi : ∀ x ∈ T, ∀ y ∈ T, ¬(Copies (atlas β A η) G (retainedPath β A η O ρ)).Adj x y)
    {i : I} {s : S} (hz : A i s = z) (hl : lineOn β (η i) s l) :
    ((T ∩ leaf β A η l i s).card:ℝ) ≤
      24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000) +
      if Position.Hit O ρ (leaf β A η l i s) then 2*(D₀:ℝ) else 0 := by
  let j := (i,absPath β (η i) s l)
  let f := atlas β A η j
  let X := univ.filter fun u => f u ∈ T
  have hm : (T ∩ leaf β A η l i s).card ≤ X.card := by
    apply le_trans _ (card_image_le (f := f))
    apply card_le_card
    intro x hx
    obtain ⟨hxT,hxL⟩ := mem_inter.mp hx
    obtain ⟨u,_,hu⟩ := mem_image.mp hxL
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu.symm ▸ hxT⟩,hu⟩
  have hx (u : S) (hu : u ∈ X) : (aug G).Adj s u := by
    have h : (Copies A (aug G) (fun _ => True)).Adj z (A i u) :=
      ht (f u) (mem_filter.mp hu).2
    rw [←hz] at h
    exact (hA.reflect h).2
  apply le_trans (Nat.cast_le.mpr hm)
  split
  next hhit =>
    have sub : X ⊆ univ.filter ((aug G).Adj s) :=
      fun u hu => mem_filter.mpr ⟨mem_univ _,hx u hu⟩
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact_mod_cast (card_le_card sub).trans (cap.degree s)
  next hn =>
    rw [add_zero]
    apply cap.indep s X hx
    intro u hu v hv he
    have hh : retainedPath β A η O ρ j := by
      refine ⟨hl,?_⟩
      intro a b hab ho
      have hm' (w : S) : f w ∈ leaf β A η l i s :=
        mem_image.mpr ⟨w,mem_univ _,rfl⟩
      exact hn ⟨f a,hm' a,f b,hm' b,f.injective.ne hab,ho⟩
    exact hi _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2 (Copies.inject hh he)

variable [Fintype I] [Fintype K] [Fintype V]

omit [Fintype K] [Fintype V] in
theorem line_cover (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x)
    (anchor : Fin 24 → Geo.Cell K) (d : Fin 24 → Geo.Dir K) :
    (T.filter fun u => ∀ i, Geo.trace β (d i) (coord A η z u i) 0 = anchor i ∧
       useDir β A η z u i (d i)) ⊆
     (star β A η z (fun i => (d i,xyz (anchor i)))).biUnion (fun X => T ∩ X) := by
  intro x hx
  obtain ⟨hxT,hx'⟩ := mem_filter.mp hx
  obtain ⟨j,_,s,a,he,hz,ha⟩ := ht x hxT
  have hsp := chart_spec hA β η (x := x) he.ne hz ha
  let l : Path K := fun i => (d i,xyz (anchor i))
  have hf (i : Fin 24) : foot β (l i).1 (rel (η j) s a x.2 i) = (l i).2 := by
    rw [foot,←hsp.1]
    exact congrArg xyz (hx' i).1
  have hl : lineOn β (η j) s l := by
    intro i
    have hh := (hx' i).2
    rw [hsp.2,act] at hh
    change (i,absLine β (η j) s i ((l i).1,foot β (l i).1 (rel (η j) s a x.2 i))) ∈ _ at hh
    rw [hf] at hh
    exact hh
  exact mem_biUnion.mpr ⟨leaf β A η l j s,
    mem_star.mpr ⟨j,s,hz,hl,rfl⟩,
    mem_inter.mpr ⟨hxT,mem_image.mpr ⟨a,mem_univ _,Prod.ext ha (rel_absPath β hf)⟩⟩⟩

theorem cost_conv (hq : 1 ≤ q) (hD : 0 < D₀) :
    16 * Position.weight q D₀ * (24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000)) +
    Position.weight q D₀ / (q:ℝ) * (2*(D₀:ℝ)) ≤
      (2:ℝ)^32 * Scale.activation q ^ 24 * Scale.d q * (q:ℝ)^((-1:ℝ)/72000) := by
  let a := Scale.activation q ^ 24 * Scale.d q
  have ha : 0 ≤ a := by unfold a Scale.d; positivity
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hd : (0:ℝ) < D₀ := by exact_mod_cast hD
  have hr : (q:ℝ)^(-(1:ℝ)) ≤ (q:ℝ)^((-1:ℝ)/72000) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by norm_num)
  calc
    _ = 384*(a*(q:ℝ)^((-1:ℝ)/72000)) + 2*(a*(q:ℝ)^(-(1:ℝ))) := by
      unfold Position.weight a
      rw [Real.rpow_neg hp.le,Real.rpow_one]
      field_simp
      <;> ring
    _ ≤ 384*(a*(q:ℝ)^((-1:ℝ)/72000)) + 2*(a*(q:ℝ)^((-1:ℝ)/72000)) := by
      gcongr
    _ = (384+2)*(a*(q:ℝ)^((-1:ℝ)/72000)) := by rw [add_mul]
    _ ≤ (2:ℝ)^32*(a*(q:ℝ)^((-1:ℝ)/72000)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold a; ring

theorem lines_bound (hq : 1 ≤ q) (hD : 0 < D₀) (cap : SeedCap G q D₀)
    (stats : Stats β A (aug G) η q D₀)
    (clean : Position.Clean (stars β A η) O q D₀ ρ)
    (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x)
    (hi : ∀ x ∈ T, ∀ y ∈ T, ¬(Copies (atlas β A η) G (retainedPath β A η O ρ)).Adj x y) :
    Geo.LineBound β T (coord A η z) (useDir β A η z)
      ((2:ℝ)^32 * Scale.activation q ^ 24 * Scale.d q * (q:ℝ)^((-1:ℝ)/72000)) := by
  intro anchor d
  let L := fun i => (d i,xyz (anchor i))
  let H := star β A η z L
  have hc : (H.card:ℝ) ≤ 16*Position.weight q D₀ :=
    le_trans (Nat.cast_le.mpr (star_count _ _ _ _ _)) (stats.lineCap _ _)
  have hh := clean H (star_mem β A η z L)
  apply le_trans (Nat.cast_le.mpr ((card_le_card (line_cover ht anchor d)).trans card_biUnion_le))
  rw [Nat.cast_sum]
  have hb : ∀ X ∈ H, ((T ∩ X).card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000) +
      if Position.Hit O ρ X then 2*(D₀:ℝ) else 0 := by
    intro X hX
    obtain ⟨i,s,hz,hl,rfl⟩ := mem_star.mp hX
    exact leaf_count cap ht hi hz hl
  refine le_trans (sum_le_sum hb) (le_trans ?_ (cost_conv hq hD))
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_right hh (by positivity))

end
end PL567.Lift
end

section
/- Combining the chart counts with the geometric density theorem. -/
namespace PL567.Lift
open Finset Filter
open scoped Classical
noncomputable section

theorem sparse (R : ℕ) (hR : 0 < R) :
    ∀ᶠ q : ℕ in atTop, ∀ e : ℕ, q = 2^e →
    ∀ {K S I V : Type} [Field K] [CharP K 2] [Fintype K] [Fintype S] [Fintype V] [Fintype I],
    Fintype.card K = q → ∀ {β : K} {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}
      {D₀ : ℕ} {O : (V × Addr K) → (V × Addr K) → Prop} {ρ : Equiv.Perm (V × Addr K)}
      {B : SimpleGraph (V × Addr K)}
      (hg : Geo.Good β) (hA : Clean A) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v),
      0 < D₀ → SeedCap G q D₀ → Stats β A (aug G) η q D₀ →
      Position.Clean (stars β A η) O q D₀ ρ →
      (∀ w (X Y : Finset (V × Addr K)), Scale.h q ≤ X.card → Scale.h q ≤ Y.card →
        (∀ x ∈ X, (frame β A G η hg hA hs).Nbr w x) →
        (∀ y ∈ Y, (frame β A G η hg hA hs).Nbr w y) → Disjoint X Y →
        (∀ x ∈ X, ∀ y ∈ Y, B.Adj x y → O (ρ x) (ρ y)) →
        ∃ x ∈ X, ∃ y ∈ Y, (frame β A G η hg hA hs).Through w x y) →
      ∀ z (T : Finset (V × Addr K)), (∀ u ∈ T, (frame β A G η hg hA hs).Nbr z u) →
        (∀ x ∈ T, ∀ y ∈ T, ¬(Copies (atlas β A η) G (retainedPath β A η O ρ)).Adj x y) →
        (∀ x ∈ T, ∀ y ∈ T, B.Adj x y → O (ρ x) (ρ y)) →
        12*R*T.card < Scale.t q := by
  have hr : 0 < (12:ℝ)*R := by positivity
  filter_upwards [eventually_ge_atTop 1,
    Geo.sparse (2^32) (1/((12:ℝ)*R)) (by norm_num) (by positivity)] with q hq h
  intro e he K S I V _ _ _ _ _ _ hk β A G η D₀ O ρ B hg hA hs hd cap stats clean pass z T ht hi hb
  have hm : ∀ X ⊆ T, ∀ Y ⊆ T, Scale.h q ≤ X.card → Scale.h q ≤ Y.card →
      Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, (frame β A G η hg hA hs).Through z x y := by
    intro X hx Y hy hX hY hdis
    exact pass z X Y hX hY (fun u hu => ht u (hx hu)) (fun u hu => ht u (hy hu)) hdis
      (fun u hu v hv => hb u (hx hu) v (hy hv))
  have bound := h e he hk hg T (coord A η z) (useDir β A η z) (nz ht) (meet hm)
    (tuple ht stats) (lines_bound hq hd cap stats clean ht hi)
  rw [one_div,lt_inv_mul_iff₀ hr] at bound
  exact_mod_cast bound

end
end PL567.Lift
end

section
namespace PL567.Lift
open Finset
open scoped Classical

theorem profile {S K V : Type} [Field K] [CharP K 2] [Fintype K] [Fintype S] [Fintype V]
    {q D₀ : ℕ} {A : Finset (S ↪ V)} {G : SimpleGraph S} {β : K}
    (hg : Geo.Good β) (hA : Clean (fun i : A => i.val))
    (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) (η : A → Draw S K)
    (hK : Fintype.card K = q) (hS : Fintype.card S = q) (size : RandomBlock.Size q D₀)
    (good : RandomBlock.Good q D₀ A) :
    (frame β (fun i : A => i.val) G η hg hA hs).Profile q := by
  exact ⟨fiber hK,good.degree_bound size hS,
    fun _ _ h => good.common_bound hS h,fun _ _ h he => good.transfer size hS h he,per hK⟩

theorem card_vertex {K V : Type} [Fintype K] [Fintype V] {q : ℕ}
    (hK : Fintype.card K = q) (hV : Fintype.card V = Scale.n q) :
    Fintype.card (V × Addr K) = Scale.N q := by
  rw [Fintype.card_prod,hV,card_addr hK,Scale.N]

end PL567.Lift
end

section
/- Connecting the lifted geometric construction to the probabilistic
   choice of clean blocks and supplements. -/
namespace PL567.Lift
open Finset Filter RandomBlock
open scoped Classical
noncomputable section

variable {q D₀ : ℕ} {S V K : Type} [Fintype S] [Fintype V] [Field K] [CharP K 2] [Fintype K]

def play (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) : Frame (V × Addr K) V :=
  frame β (fun i : W.val => i.val) G η hg (Sound.block W.property.1) hs

theorem play_profile (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) (hS : Fintype.card S = q)
    (hK : Fintype.card K = q) (size : Size q D₀) :
    (play β G W η hg hs).Profile q :=
  profile hg (Sound.block W.property.1) hs η hK hS size W.property.1

theorem play_base_mix (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) (hS : Fintype.card S = q)
    (hK : Fintype.card K = q) (size : Size q D₀) (hq : 10^12 ≤ q) :
    (play β G W η hg hs).Mixed ⊥ (Scale.h q) :=
  (play_profile β G W η hg hs hS hK size).base_mix hq (Frame.no_fork W.property.2)

def board (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (z : Finset (Sym2 (V × Addr K))) (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) :
    Board (V × Addr K) V where
  p := play β G W η hg hs
  B := (play β G W η hg hs).B z
  H := stars β (fun i : W.val => i.val) η
  J O := Copies (atlas β (fun i : W.val => i.val) η) G
    (fun i => allowed η i ∧ Keep (atlas β (fun i : W.val => i.val) η) O i)

end
noncomputable section

theorem board_ok :
    ∀ᶠ q : ℕ in atTop, ∀ {D₀ : ℕ} {S K V : Type} [Fintype S] [Field K] [CharP K 2]
      [Fintype K] [Fintype V] [DecidableEq (V × Addr K)]
      (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
      (z : Finset (Sym2 (V × Addr K))) (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v),
      Fintype.card S = q → Fintype.card K = q → Fintype.card V = Scale.n q →
      (∃ e : ℕ, q = 2^e) → Size q D₀ → Safe G → SeedCap G q D₀ →
      Stats β (fun i : W.val => i.val) (aug G) η q D₀ → (play β G W η hg hs).Legal q z →
      (board β G W η z hg hs).Ok q D₀ := by
  filter_upwards [eventually_ge_atTop (10^12),sparse R₀ (by decide)] with q hq sp
  intro D₀ S K V _ _ _ _ _ _ β G W η z hg hs hS hK hV hp size safe cap stats legal
  obtain ⟨e,he⟩ := hp
  let b := board β G W η z hg hs
  let A := fun i : W.val => i.val
  have hA : Clean A := Sound.block W.property.1
  have hc := clean hg hA η
  have hp := play_profile β G W η hg hs hS hK size
  have hm := hp.legal_mix hq (Frame.no_fork W.property.2) legal
  have hsup := legal.supp
  have hsafe : Safe (play β G W η hg hs).J := hc.safe safe
  refine ⟨hp,hm.1,fun x y h => h.1,stars_spec hA stats hK hV hS,
    hm.2,hsup.safe hsafe,hsup,?_,?_⟩
  · intro O
    exact hc.retains (O:=O) (B':=b.trim O) hsup (fun _ _ h => h.1) (fun _ _ h => h.2.1)
  · intro c ρ hclean hpass w T hn hi
    apply sp e he hK (B := b.B) hg hA hs (lt_of_lt_of_le (by decide : 0 < 2) size.degree)
      cap stats hclean hpass w T hn
    · exact fun x hx y hy h => hi x hx y hy (.inl h)
    · intro x hx y hy h
      by_contra ho
      have hn' : ¬ c.O (ρ y) (ρ x) := fun hc' => ho (Frame.Blocked.symm hc')
      exact hi x hx y hy (.inr ⟨h,ho,hn'⟩)

end
end PL567.Lift
end

section
/- Hamming seeds with small independent sets in augmented neighborhoods.
   The actual edges and the neighbors used for geometric counting differ. -/
namespace PL567
open Finset Filter
open scoped Classical
noncomputable section

def SeedSupply : Prop :=
  ∀ᶠ k : ℕ in atTop, let q : ℕ := 2^(208*k);
    ∃ (S : Type) (_ : Fintype S) (G : SimpleGraph S) (D₀ : ℕ),
    Fintype.card S = q ∧ 2 ≤ D₀ ∧ D₀ ≤ q ∧ Safe G ∧
    (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) ∧
    (∀ s, (univ.filter ((aug G).Adj s)).card ≤ 2*D₀) ∧
    (∀ s (X : Finset S), (∀ u ∈ X, (aug G).Adj s u) →
      (∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) →
      (X.card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000))

def Supply : Prop :=
  ∀ᶠ k : ℕ in atTop, let q : ℕ := 2^(208*k);
    ∃ (U : Type) (_ : Fintype U) (R : SimpleGraph U),
      Fintype.card U = Scale.N q ∧ Safe R ∧ Sparse R (Scale.t q)

theorem field_sizes : Tendsto (fun k : ℕ => (2 : ℕ)^(208*k)) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun k : ℕ => 2 ^ k) ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ)))
  exact fun k => Nat.pow_le_pow_right (by decide) (by omega)

theorem scenario (seed : SeedSupply) (build : ∀ᶠ q : ℕ in atTop, ∀ (D₀ : ℕ) (S K : Type)
    [Fintype S] [Field K] [Fintype K] [CharP K 2] [Nonempty (S ≃ K)]
    (G : SimpleGraph S) (β : K), Fintype.card S = q → Fintype.card K = q →
    Geo.Good β → Safe G → (∀ ⦃u v⦄, D G u v → ¬G.Adj u v) →
    (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) →
    (∀ s, (univ.filter ((aug G).Adj s)).card ≤ 2*D₀) →
    (∀ s (X : Finset S), (∀ u ∈ X, (aug G).Adj s u) →
      (∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) →
      (X.card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000)) →
    RandomBlock.Size q D₀ → (∃ e : ℕ, q = 2^e) →
    ∃ (U : Type) (_ : Fintype U) (R : SimpleGraph U),
      Fintype.card U = Scale.N q ∧ Safe R ∧ Sparse R (Scale.t q)) : Supply := by
  unfold Supply
  unfold SeedSupply at seed
  filter_upwards [seed,field_sizes.eventually build,field_sizes.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1] with k hs hb hq hk
  obtain ⟨S,t,G,d,hc,hd,hmax,hg,hlo,hhi,hind⟩ := hs
  let e := 208*k
  let K := GaloisField 2 e
  let _ : Fintype K := Fintype.ofFinite _
  have hf : Fintype.card K = 2^e := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 e (by unfold e; omega)
  let _ : Nonempty (S ≃ K) := Fintype.card_eq.mp (hc.trans hf.symm)
  obtain ⟨β,hβ⟩ := Geo.good_exists K
  exact hb d S K G β hc hf hβ hg hg.1 hlo hhi hind ⟨hq,hd,hmax⟩ ⟨e,rfl⟩

end
end PL567
end

section
/- The two-stage measure before sampling the independent supplemental edges.
   Its support is restricted to draws with all local geometric estimates.
   The loss at each conditioning step is at most a factor of two. -/
namespace PL567.Lift
open Finset Scale RandomBlock Filter
open scoped Classical
noncomputable section

variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V]
  {q D₀ : ℕ}

abbrev Stage (V : Type) [Fintype V] (β : K) (G : SimpleGraph S) (q D₀ : ℕ) :=
  Σ W : ReadySample S V q D₀, GoodDraws β G W

def stageJ (β : K) (G : SimpleGraph S) (i : Stage V β G q D₀)
    (O : (V × Addr K) → (V × Addr K) → Prop) :=
  Copies (atlas β (fun j : i.1.val => j.val) i.2.val) G
    (fun k => allowed i.2.val k ∧ Keep (atlas β (fun j : i.1.val => j.val) i.2.val) O k)

variable [CharP K 2] [Nonempty (S ≃ K)]

theorem win_probability (β : K) (G : SimpleGraph S)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v)
    (size : Size q D₀) (hS : Fintype.card S = q) (hK : Fintype.card K = q)
    (hV : Fintype.card V = n q) (hd : ∀ u, D₀ ≤ (univ.filter (G.Adj u)).card)
    (hε : eps q ≤ 1/1000) (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ))
    (second : ∀ W : ReadySample S V q D₀, Law (GoodDraws β G W))
    (hsecond : ∀ (W : ReadySample S V q D₀) (F : (W.val → Draw S K) → Prop),
      (second W).P (fun η => F η.val) ≤
      2 * (Law.pi fun _ : W.val => random S K q (by have := size.seed; omega)).P F)
    (small : (N q:ℝ)^(t q) * (Real.exp (-(Position.u q * d q)/(64*(n q:ℝ))) +
      Real.exp (-(Position.u q * d q)/(8*(n q:ℝ)) * Position.hit q)) ≤ 1/100)
    (c : Board (V × Addr K) V) (σ : Equiv.Perm (V × Addr K)) :
    ((base size hS hV hε hb).bind second).P (fun i =>
      Position.Thin (play β G i.1 i.2.val hg hs).label c.O q σ ∧
      ¬(play β G i.1 i.2.val hg hs).Wins c.p c.B (stageJ β G i (c.against σ)) q σ) ≤ 1/10 := by
  let μ := (base size hS hV hε hb).bind second
  by_cases thin : Position.Thin Prod.fst c.O q σ
  · have reflO (x) : c.O x x := Or.inl (fun e => e.1 rfl)
    have sym : ∀ ⦃x y⦄, c.O x y → c.O y x := fun _ _ => Frame.Blocked.symm
    refine le_trans (Law.P_mono (D:=μ) ?_)
      (A_bound β G c.O σ size hS hK hV hd hε hb second hsecond reflO sym thin small)
    intro i fail
    by_contra hn
    apply fail.2
    intro T ht inj none
    exact le_of_not_gt (fun h => hn ⟨T,ht,inj,none,h⟩)
  · refine le_trans (Law.P_mono (D:=μ) (G:=fun _ => False) ?_) ?_
    · intro i e
      exact thin e.1
    · rw [Law.P_false]
      norm_num

end
end PL567.Lift
end

section
/- Joining the first two stages, then sampling supplements and placing
   an independent pair of boards. The labels and cell parameters remain
   abstract until the final choice of the vertex type. -/
namespace PL567.Lift
open Finset Scale RandomBlock Filter
open scoped Classical Topology
noncomputable section

def Valid : Prop := ∀ {S K V : Type} [Field K] [Fintype S] [Fintype K]
    [Fintype V] [Nonempty (S ≃ K)] {G : SimpleGraph S} {q D₀ : ℕ} {U : Finset (S ↪ V)}
    (β : K) (_ : Size q D₀) (he : 1 ≤ q), Fintype.card S = q → Fintype.card K = q →
    Fintype.card V = n q → Good q D₀ U →
    (∀ z, (univ.filter (G.Adj z)).card ≤ 2*D₀) → 1000 ≤ q →
    (Law.pi fun _ : U => random S K q he).P
      (fun η => ¬ Stats β (fun i : U => i.val) G η q D₀) ≤ 1/2

private lemma tends {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ q : ℕ in atTop, f q ≤ 1/1000 :=
  (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000))).mono fun _ u => le_of_lt u

theorem provide (valid : Valid) : ∀ᶠ q : ℕ in atTop,
    ∀ {D₀ : ℕ} {S K V : Type} [Fintype S] [Field K] [Fintype K] [CharP K 2]
      [Nonempty (S ≃ K)] [Fintype V] (G : SimpleGraph S) (β : K),
    Fintype.card S = q → Fintype.card K = q → Fintype.card V = n q →
    Geo.Good β → Safe G → (∀ ⦃u v⦄, D G u v → ¬G.Adj u v) →
    (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) →
    (∀ s, (univ.filter ((aug G).Adj s)).card ≤ 2*D₀) →
    SeedCap G q D₀ → Size q D₀ → (∃ e : ℕ, q = 2^e) →
    ∃ R : SimpleGraph (V × Addr K), Safe R ∧ Sparse R (t q) := by
  have eps_small := tends eps_zero
  filter_upwards [Board.upgrade,board_ok,Position.target_small,crowd_budget,eps_small,
    eventually_ge_atTop (10^12)] with q upgrade ok small pay hε hq
  intro D₀ S K V _ _ _ _ _ _ G β hS hK hV hg safe hs hd deg cap size power
  have he : 1 ≤ q := by omega
  have hfail (W : ReadySample S V q D₀) :=
    valid (G:=aug G) β size he hS hK hV W.property.1 deg (by omega)
  let second := fun W : ReadySample S V q D₀ =>
    (Law.pi fun _ : W.val => random S K q he).select
      (fun η => Stats β (fun i : W.val => i.val) (aug G) η q D₀) (hfail W)
  have hsecond (W : ReadySample S V q D₀) (F : (W.val → Draw S K) → Prop) :
      (second W).P (fun η => F η.val) ≤
      2 * (Law.pi fun _ : W.val => random S K q he).P F :=
    (Law.pi fun _ : W.val => random S K q he).P_select _ (hfail W) F
  let μ : Law (Stage V β G q D₀) := (base size hS hV hε pay.1).bind second
  let p := fun i : Stage V β G q D₀ => play β G i.1 i.2.val hg hs
  let J := fun i : Stage V β G q D₀ => stageJ β G i
  let b := fun (i : Stage V β G q D₀) (z : (p i).Extra q) => board β G i.1 i.2.val z.val hg hs
  refine upgrade μ p J b D₀ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hq (card_vertex hK hV) pay.2 ?_ ?_ hV (le_trans (by decide : 1 ≤ 2) size.degree)
    size.max ?_ ?_
  · intro i
    exact play_profile β G i.1 i.2.val hg hs hS hK size
  · intro i
    exact play_base_mix β G i.1 i.2.val hg hs hS hK size hq
  · intro i z
    exact ok β G i.1 i.2.val z.val hg hs hS hK hV power size safe cap i.2.property z.property
  · intro c σ
    exact win_probability β G hg hs size hS hK hV hd hε pay.1 second hsecond small c σ

theorem supply (seed : SeedSupply) (valid : Valid) : Supply := by
  apply scenario seed
  filter_upwards [provide valid] with q found
  intro D₀ S K _ _ _ _ _ G β hS hK hg safe hs hd deg cap size power
  have hv := Fintype.card_fin (n q)
  obtain ⟨R,ha,hb⟩ := found G β hS hK hv hg safe hs hd deg ⟨deg,cap⟩ size power
  exact ⟨_,_,R,card_vertex hK hv,ha,hb⟩

end
end PL567.Lift
end

section
namespace PL567.Lift
open Finset RandomBlock Scale
open scoped Classical
noncomputable section

variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V] [Nonempty (S ≃ K)]
  {G : SimpleGraph S} {q D : ℕ} {U : Finset (S ↪ V)}

def draws (S K : Type) [Field K] [Fintype S] [Fintype K] [Nonempty (S ≃ K)]
    (q : ℕ) (he : 1 ≤ q) (U : Finset (S ↪ V)) : Law (U → Draw S K) :=
  Law.pi fun _ : U => random S K q he

lemma cell_fail (β : K) (size : Size q D) (he : 1 ≤ q) (hs : Fintype.card S = q)
    (hk : Fintype.card K = q) (g : Good q D U)
    (deg : ∀ z, (univ.filter (G.Adj z)).card ≤ 2*D)
    (z : V) (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) :
    (draws S K q he U).P (fun η =>
      (∀ i, (P i).card ≤ 2) ∧
      (2:ℝ)^32 * d q / (b q:ℝ) * activation q^(∑ i, (P i).card) <
        (cells β (fun i : U => i.val) G η z p P:ℝ)) ≤ Real.exp (-(q:ℝ)^4) := by
  by_cases hp : ∀ i, (P i).card ≤ 2
  · have sum : (∑ i, (P i).card) ≤ 48 := by
      apply le_trans (sum_le_sum fun i _ => hp i)
      simp
    have hd := prices size _ sum
    simp only [hp,implies_true,true_and]
    refine (P_total size hs g z (random S K q he) (fun s ω => countCells β G ω s p P)
        ?_ ?_ ?_ hd.1 hd.2)
    · have ha : 0 ≤ activation q := by unfold activation; positivity
      positivity
    · intro a x
      exact (card_filter_le ..).trans (card_univ.trans hs).le
    · intro a
      have hg : ((univ.filter (G.Adj a)).card:ℝ) ≤ 2*D := by exact_mod_cast deg a
      have ha : 0 ≤ activation q := by unfold activation; positivity
      exact (E_countCells q he β G a p P hk (by have := size.seed; omega)).trans
        (mul_le_mul_of_nonneg_right hg (by positivity))
  · simp only [hp,false_and,Law.P_false]
    exact (Real.exp_pos _).le

lemma line_fail (β : K) (size : Size q D) (he : 1 ≤ q) (hs : Fintype.card S = q)
    (g : Good q D U) (z : V) (l : Path K) :
    (draws S K q he U).P (fun η =>
      16 * Position.weight q D < (lines β (fun i : U => i.val) η z l:ℝ)) ≤
    Real.exp (-(q:ℝ)^4) := by
  obtain ⟨h₁,h₂⟩ := line_prices size
  have ha : 0 ≤ activation q := by unfold activation; positivity
  refine P_total size hs g z (random S K q he)
    (fun s ω => if lineOn β ω s l then 1 else 0) (by positivity) ?_ ?_ h₁ h₂
  · intro s ω
    split <;> omega
  · intro s
    have t := P_lineOn q he β s l
    simpa [Law.P] using t.le

lemma total_small {x : ℝ} (hx : 1000 ≤ x) :
    x^720 * Real.exp (24*x^2) * Real.exp (-x^4) ≤ 1/1000 := by
  have hx0 : 0 ≤ x := by linarith
  have h : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h₂ : 1000 * x^2 ≤ x^3 := by
    have ht := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    linarith only [ht]
  have h₃ : x^3 ≤ x^4 := pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 4)
  have h₄ : x ≤ x^2 := by nlinarith
  have he : 720*x + 24*x^2 + -x^4 ≤ -x := by linarith only [h₂,h₃,h₄,hx0]
  apply le_trans (b:=(Real.exp x)^720 * Real.exp (24*x^2) * Real.exp (-x^4))
  · gcongr
  · rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    have hg : (720:ℕ)*x + 24*x^2 + -x^4 ≤ -x := by exact_mod_cast he
    apply le_trans (Real.exp_le_exp.mpr hg)
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (hx.trans h)

lemma domains (K : Type) [Field K] [Fintype K] {q : ℕ} (hk : Fintype.card K = q)
    (hq : 1000 ≤ q) :
    (Fintype.card (Fin 24 → Geo.Cell K):ℝ) *
      Fintype.card (Fin 24 → Finset (Geo.Dir K)) ≤
        (q:ℝ)^120 * Real.exp (24*(q:ℝ)^2) ∧
    (Fintype.card (Path K):ℝ) ≤ (q:ℝ)^120 * Real.exp (24*(q:ℝ)^2) := by
  have hd : Fintype.card (Geo.Dir K) ≤ q^2 := by
    rw [Geo.card_dir,hk,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  constructor
  · simp only [Geo.Cell,Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,
      hk,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [←pow_mul]
      exact pow_le_pow_right₀ hp (by decide)
    · rw [←pow_mul]
      have v : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      apply le_trans (pow_le_pow_left₀ (by norm_num) v _)
      rw [←Real.exp_nat_mul,mul_one]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num)
  · have hL : Fintype.card (Line K) ≤ q^5 := by
      unfold Line Space
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hk]
      exact (Nat.mul_le_mul_right (q^3) hd).trans (by rw [←pow_add])
    have hP : Fintype.card (Path K) ≤ q^120 := by
      unfold Path
      rw [Fintype.card_fun,Fintype.card_fin]
      exact (Nat.pow_le_pow_left hL 24).trans (by rw [←pow_mul])
    exact (show (Fintype.card (Path K):ℝ) ≤ (q:ℝ)^120 by exact_mod_cast hP).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

theorem failure (β : K) (size : Size q D) (he : 1 ≤ q) (hs : Fintype.card S = q)
    (hk : Fintype.card K = q) (hv : Fintype.card V = n q) (g : Good q D U)
    (deg : ∀ z, (univ.filter (G.Adj z)).card ≤ 2*D) (hq : 1000 ≤ q) :
    (draws S K q he U).P (fun η => ¬ Stats β (fun i : U => i.val) G η q D) ≤ 1/2 := by
  let L := draws S K q he U
  let A := fun z p (P : Fin 24 → Finset (Geo.Dir K)) (η : U → Draw S K) =>
    (∀ i, (P i).card ≤ 2) ∧
      (2:ℝ)^32 * d q / (b q:ℝ) * activation q^(∑ i, (P i).card) <
        (cells β (fun i : U => i.val) G η z p P:ℝ)
  let B := fun z l (η : U → Draw S K) =>
      16 * Position.weight q D < (lines β (fun i : U => i.val) η z l:ℝ)
  let F := fun (η : U → Draw S K) => ∃ z p P, A z p P η
  let H := fun (η : U → Draw S K) => ∃ z l, B z l η
  have sub : L.P (fun η => ¬Stats β (fun i : U => i.val) G η q D) ≤ L.P F + L.P H := by
    refine le_trans (Law.P_mono (D:=L) (F:=fun η => ¬Stats β (fun i : U => i.val) G η q D) (G:=fun η => F η ∨ H η) ?_) (L.P_or F H)
    intro η bad
    by_cases hf : F η
    · exact Or.inl hf
    by_cases hh : H η
    · exact Or.inr hh
    unfold F A at hf
    unfold H B at hh
    simp only [not_exists,not_and,not_lt] at hf hh
    exact False.elim (bad ⟨hf,hh⟩)
  have h1 (z : V) (p : Fin 24 → Geo.Cell K) :=
    L.P_const (A z p) (cell_fail β size he hs hk g deg z p)
  have h2 (z : V) := L.P_const (fun p η => ∃ P, A z p P η) (h1 z)
  have h3 := L.P_const (fun z η => ∃ p P, A z p P η) h2
  have h4 (z : V) := L.P_const (B z) (line_fail β size he hs g z)
  have h5 := L.P_const (fun z η => ∃ l, B z l η) h4
  have small (x : ℝ) (l : x ≤ (q:ℝ)^120 * Real.exp (24*(q:ℝ)^2)) :
      (Fintype.card V:ℝ) * (x * Real.exp (-(q:ℝ)^4)) ≤ 1/1000 := by
    rw [hv,n,Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right l (Real.exp_pos _).le) (by positivity)) ?_
    rw [←mul_assoc,←mul_assoc,← pow_add]
    exact total_small (by exact_mod_cast hq)
  have ds := domains K hk hq
  rw [← mul_assoc (Fintype.card (Fin 24 → Geo.Cell K):ℝ)] at h3
  exact sub.trans ((add_le_add (h3.trans (small _ ds.1)) (h5.trans (small _ ds.2))).trans
    (by norm_num))

end
end PL567.Lift
end

section
/- Upper construction; a ternary seed suffices. -/
namespace PL567

theorem supply_of_seed813 (seed : SeedSupply) : Supply := by
  apply Lift.supply seed
  intro S K V _ _ _ _ _ G q D₀ U β size he hs hk hv g deg hq
  exact Lift.failure β size he hs hk hv g deg hq

end PL567
end

section
noncomputable section
open Finset
namespace Spin813
variable {n : ℕ} {A : Type} [DecidableEq A]

def diff (a b : A) : ℕ := if a = b then 0 else 1

def hd (x y : Fin n → A) : ℕ := ∑ i : Fin n, diff (x i) (y i)

lemma hd_triangle (x y z : Fin n → A) : hd x z ≤ hd x y + hd y z := by
  unfold hd
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold diff
  split_ifs <;> first | omega | grind

lemma hd_self (x : Fin n → A) : hd x x = 0 := by simp [hd, diff]

lemma hd_comm (x y : Fin n → A) : hd x y = hd y x := by
  unfold hd
  refine sum_congr rfl fun i _ => ?_
  unfold diff
  by_cases h : x i = y i
  · simp [h]
  · simp [h,Ne.symm h]

abbrev Bit (m : ℕ) := Fin m → Bool

def flip (x : Bit n) : Bit n := fun i => !x i

lemma flip_flip (x : Bit n) : flip (flip x) = x := by ext; simp [flip]

def loss : ℝ := 251/250

lemma gain : 1 < loss := by norm_num [loss]

private def r : ℝ := 33/32
private def z : ℝ := 4225/1056

private lemma rpos : 0 < r := by norm_num [r]
private lemma rone : 1 ≤ r := by norm_num [r]
private lemma zpos : 0 < z := by norm_num [z]

private def high (f : Bit n → ℕ) : ℝ := ∑ x, r^(f x)
private def low (f : Bit n → ℕ) : ℝ := ∑ x, (r^(f x))⁻¹

private lemma high_nonneg (f : Bit n → ℕ) : 0 ≤ high f :=
  sum_nonneg fun _ _ => (pow_pos rpos _).le

private lemma low_nonneg (f : Bit n → ℕ) : 0 ≤ low f :=
  sum_nonneg fun _ _ => (inv_pos.mpr (pow_pos rpos _)).le

private def cut (f : Bit (n+1) → ℕ) (b : Bool) : Bit n → ℕ :=
  fun x => f (Fin.cons b x)

private lemma cut_hd (x y : Bit n) (b c : Bool) :
    hd (Fin.cons b x : Bit (n+1)) (Fin.cons c y) = diff b c + hd x y := by
  simp [hd, Fin.sum_univ_succ]

private lemma halves (v : Bit (n+1) → ℝ) :
    (∑ x, v x) = (∑ x : Bit n, v (Fin.cons false x)) +
                  ∑ x : Bit n, v (Fin.cons true x) := by
  let e : Bool × Bit n ≃ Bit (n+1) :=
    { toFun := fun t => Fin.cons t.1 t.2
      invFun := fun u => (u 0, fun i => u i.succ)
      left_inv := by intro u; ext <;> simp
      right_inv := by intro u; funext i; cases i using Fin.cases <;> simp }
  rw [← Equiv.sum_comp e v, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma moment (n : ℕ) (f : Bit n → ℕ)
    (hf : ∀ x y, f x ≤ f y + hd x y) : high f * low f ≤ z^n := by
  induction n with
  | zero =>
    let x : Bit 0 := fun i => Fin.elim0 i
    have eq : (univ : Finset (Bit 0)) = {x} := by
      ext y; exact iff_of_true (mem_univ _) (mem_singleton.mpr (Subsingleton.elim _ _))
    simp only [high, low, eq, sum_singleton, pow_zero]
    exact le_of_eq (mul_inv_cancel₀ (pow_pos rpos _).ne')
  | succ n ih =>
    have same (b : Bool) : high (cut f b) * low (cut f b) ≤ z^n := by
      apply ih
      intro x y
      simpa [cut, cut_hd, diff] using hf (Fin.cons b x) (Fin.cons b y)
    have other (b c : Bool) : high (cut f b) * low (cut f c) ≤ r * z^n := by
      have up : high (cut f b) ≤ r * high (cut f c) := by
        unfold high
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [mul_comm, ← pow_succ]
        apply pow_le_pow_right₀ rone
        have h := hf (Fin.cons b x) (Fin.cons c x)
        rw [cut_hd, hd_self, add_zero] at h
        exact h.trans (Nat.add_le_add_left (by unfold diff; split <;> omega) _)
      calc
        _ ≤ (r * high (cut f c)) * low (cut f c) :=
          mul_le_mul_of_nonneg_right up (low_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (same c) rpos.le
    let a := high (cut f false)
    let b := high (cut f true)
    let c := low (cut f false)
    let d := low (cut f true)
    have p : a*c ≤ z^n := same false
    have q : b*d ≤ z^n := same true
    have u : a*d ≤ r*z^n := other false true
    have v : b*c ≤ r*z^n := other true false
    have w : (a*c)*(b*d) ≤ z^n*z^n := mul_le_mul p q
      (mul_nonneg (high_nonneg _) (low_nonneg _)) (pow_pos zpos _).le
    have m := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)
    have cross : a*d+b*c ≤ (z-2)*z^n := by
      apply le_of_mul_le_mul_left _ (mul_pos rpos (pow_pos zpos n))
      have rel : r*(z-2)=r^2+1 := by norm_num [r,z]
      calc
        _ ≤ (r^2+1)*(z^n*z^n) := by nlinarith only [w,m]
        _ = _ := by rw [← rel]; ring
    unfold high low
    rw [halves, halves (fun x => (r ^ f x)⁻¹), pow_succ]
    change (a+b)*(c+d) ≤ z^n*z
    nlinarith only [p,q,cross]

theorem separated (k : ℕ) (S : Finset (Bit (128*k)))
    (h : ∀ x ∈ S, ∀ y ∈ S, 2*k ≤ hd (flip x) y) :
    (S.card : ℝ) * loss^k ≤ (Fintype.card (Bit (128*k)) : ℝ) := by
  have lpos := zero_lt_one.trans gain
  rcases S.eq_empty_or_nonempty with e|e
  · simp [e]
  let f : Bit (128*k) → ℕ := fun x => (S.image (hd x)).min' (e.image _)
  have ub (x y) (hy : y ∈ S) : f x ≤ hd x y :=
    min'_le _ _ (mem_image_of_mem _ hy)
  have hit (x) : ∃ y ∈ S, hd x y = f x := mem_image.mp (min'_mem _ _)
  have lip (x y) : f x ≤ f y + hd x y := by
    obtain ⟨w,hw,ew⟩ := hit y
    rw [← ew, add_comm]
    exact (ub x w hw).trans (hd_triangle x y w)
  have lo : (S.card : ℝ) ≤ low f := by
    calc
      _ = ∑ x ∈ S, (r ^ f x)⁻¹ := by
        have E : (∑ x ∈ S, (r ^ f x)⁻¹) = ∑ _ ∈ S, (1:ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          have := ub x x hx
          rw [hd_self] at this
          simp [Nat.eq_zero_of_le_zero this]
        rw [E]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        (inv_pos.mpr (pow_pos rpos _)).le
  have hi : (S.card : ℝ) * r^(2*k) ≤ high f := by
    calc
      _ = ∑ _ ∈ S, r^(2*k) := by simp
      _ ≤ ∑ x ∈ S, r ^ f (flip x) := by
        refine sum_le_sum fun x hx => pow_le_pow_right₀ rone ?_
        obtain ⟨y,hy,ey⟩ := hit (flip x)
        rw [← ey]
        exact h x hx y hy
      _ = ∑ x ∈ S.image flip, r ^ f x := by
        rw [sum_image (Function.LeftInverse.injective flip_flip).injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (pow_pos rpos _).le
  have main := (mul_le_mul hi lo (Nat.cast_nonneg _) (high_nonneg _)).trans (moment _ f lip)
  have numeric : z^128 * loss^2 ≤ (2:ℝ)^(128*2)*r^2 := by
    norm_num [z,loss,r]
  have m := pow_le_pow_left₀ (by have := zpos; positivity) numeric k
  have size : (Fintype.card (Bit (128*k)) : ℝ) = (2:ℝ)^(128*k) := by
    simp [Bit]
  rw [size]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos rpos (2*k))
  calc
    _ = (S.card * r^(2*k) * S.card : ℝ)*(loss^2)^k := by rw [← pow_mul loss, mul_comm 2 k, pow_mul loss]; ring
    _ ≤ z^(128*k)*(loss^2)^k := mul_le_mul_of_nonneg_right main (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_pow, ← pow_mul z, ← pow_mul (2:ℝ), ← pow_mul r] at m
      rw [← pow_mul (2:ℝ), show 128*k*2=128*2*k by ring]
      exact m

end Spin813
end
end

section
noncomputable section
open Finset
namespace Spin813
variable {n k : ℕ}

abbrev Word (m : ℕ) := Fin m → Fin 3
abbrev Space (k : ℕ) := Word (128*k)

def wt (x : Word n) : ℕ := (univ.filter fun i => x i = 0).card

lemma wt_hd (x : Word n) : wt x + hd 0 x = n := by
  unfold wt hd
  rw [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.zero_apply, diff]
      by_cases h : x i = 0
      · simp [h]
      · simp [h,Ne.symm h]
    _ = n := by simp

private def pair (b u v c : Bool) : Fin 3 :=
  if b then (if c = u then 0 else 1) else if (if c then v else u) then 1 else 2

private lemma pair_dist : ∀ b u v w z : Bool,
    2 ≤ diff (pair b u v true) (pair b w z true) +
      diff (pair b u v false) (pair b w z false) + 2*(diff (!v) z + diff (!u) w) := by
  decide

private lemma pair_zero : ∀ b u v : Bool,
    (if pair b u v true = 0 then 1 else 0) +
      (if pair b u v false = 0 then 1 else 0) = (if b then 1 else 0) := by
  decide

private def idx (k : ℕ) : Fin (64*k) × Bool ≃ Fin (128*k) :=
  Fintype.equivOfCardEq (by simp; omega)

private def encode (T : Finset (Fin (64*k))) (x : Bit (128*k)) : Space k :=
  fun i =>
    let j := (idx k).symm i
    pair (decide (j.1 ∈ T)) (x (idx k (j.1,false))) (x (idx k (j.1,true))) j.2

private lemma wt_encode (T : Finset (Fin (64*k))) (x : Bit (128*k)) :
    wt (encode T x) = T.card := by
  unfold wt
  rw [card_filter, ← Equiv.sum_comp (idx k), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,encode,Equiv.symm_apply_apply,pair_zero,decide_eq_true_eq]
  simp

private lemma dist_encode (T : Finset (Fin (64*k))) (x y : Bit (128*k)) :
    128*k ≤ hd (encode T x) (encode T y) + 2 * hd (flip x) y := by
  unfold hd
  rw [mul_sum, ← sum_add_distrib, ← Equiv.sum_comp (idx k), Fintype.sum_prod_type]
  calc
    _ = ∑ _i : Fin (64*k), 2 := by simp; omega
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      simp only [Fintype.sum_bool,encode,Equiv.symm_apply_apply,flip]
      have h := pair_dist (decide (i ∈ T)) (x (idx k (i,false))) (x (idx k (i,true)))
        (y (idx k (i,false))) (y (idx k (i,true)))
      omega

theorem layer_map (k t : ℕ) (ht : t ≤ 4*k) :
    ∃ e : Bit (128*k) → Space k, (∀ x, wt (e x) = t) ∧
      ∀ x y, 128*k ≤ hd (e x) (e y) + 2 * hd (flip x) y := by
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (64*k)))) (n:=t)
    (by simp; omega)
  exact ⟨encode T, fun x => (wt_encode T x).trans hT, dist_encode T⟩

private def move (p : Equiv.Perm (Fin n)) (r : Fin n → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Word n) where
  toFun x i := r i (x (p i))
  invFun x i := (r (p.symm i)).symm (x (p.symm i))
  left_inv x := by ext; simp
  right_inv x := by ext; simp

private lemma move_hd (p : Equiv.Perm (Fin n)) (r : Fin n → Equiv.Perm (Fin 3)) (x y : Word n) :
    hd (move p r x) (move p r y) = hd x y := by
  unfold hd
  rw [← Equiv.sum_comp p (fun i => diff (x i) (y i))]
  refine sum_congr rfl fun i _ => ?_
  simp [diff,move]

theorem rebase (x : Word n) :
    ∃ e : Equiv.Perm (Word n), e x = 0 ∧ ∀ a b, hd (e a) (e b) = hd a b := by
  refine ⟨move (Equiv.refl _) (fun i => Equiv.swap (x i) 0),?_, move_hd _ _⟩
  ext; simp [move]

theorem move_zero (x y : Word n) (h : wt x = wt y) :
    ∃ e : Equiv.Perm (Word n), e 0 = 0 ∧ (∀ a b, hd (e a) (e b) = hd a b) ∧ e x = y := by
  let t : {i // y i = 0} ≃ {i // x i = 0} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h.symm)
  let p := t.extendSubtype
  let r := fun i => Equiv.swap (x (p i)) (y i)
  refine ⟨move p r,?_, move_hd _ _, ?_⟩
  · funext i
    change Equiv.swap (x (p i)) (y i) 0 = 0
    by_cases hy : y i = 0
    · have hx : x (p i) = 0 := t.extendSubtype_mem i hy
      simp [hx,hy]
    · have hx : x (p i) ≠ 0 := t.extendSubtype_not_mem i hy
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm hy)
  · funext i
    exact Equiv.swap_apply_left _ _

end Spin813
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Spin813
variable {n k : ℕ}

def far (k : ℕ) (x : Space k) := univ.filter fun y => 128*k ≤ hd x y + 4*k

lemma far_mem {x y : Space k} : y ∈ far k x ↔ 128*k ≤ hd x y + 4*k := by
  simp [far]

private abbrev Rot (n : ℕ) :=
  {p : Equiv.Perm (Word n) // p 0 = 0 ∧ ∀ x y, hd (p x) (p y) = hd x y}

private def shift (p : Rot n) : Equiv.Perm (Rot n) where
  toFun q := ⟨p.1.trans q.1,by
    constructor
    · simp [p.2.1,q.2.1]
    · intro x y; simp [q.2.2,p.2.2]⟩
  invFun q := ⟨p.1.symm.trans q.1,by
    constructor
    · have e := p.1.symm_apply_apply 0
      rw [p.2.1] at e
      simp [e,q.2.1]
    · intro x y
      simp only [Equiv.trans_apply,q.2.2]
      simpa using (p.2.2 (p.1.symm x) (p.1.symm y)).symm⟩
  left_inv q := by apply Subtype.ext; ext x; simp
  right_inv q := by apply Subtype.ext; ext x; simp

private lemma stable (p : Rot n) (x : Word n) : wt (p.val x) = wt x := by
  have h := p.2.2 0 x
  rw [p.2.1] at h
  have := wt_hd x
  have w := wt_hd (p.val x)
  omega

private def test (A : Finset (Word n)) (x : Word n) : ℝ :=
  ∑ p : Rot n, if p.val x ∈ A then (1:ℝ) else 0

private lemma common (A : Finset (Word n)) {x y : Word n} (h : wt x = wt y) :
    test A x = test A y := by
  obtain ⟨p,hp,hiso,e⟩ := move_zero x y h
  subst y
  unfold test
  exact (Equiv.sum_comp (shift ⟨p,hp,hiso⟩)
    (fun q : Rot n => if q.val x ∈ A then (1:ℝ) else 0)).symm

private lemma test_sum (A T : Finset (Word n)) (sub : A ⊆ T)
    (pres : ∀ p : Rot n, ∀ x ∈ T, p.val x ∈ T) :
    ∑ x ∈ T, test A x = (Fintype.card (Rot n):ℝ)*A.card := by
  unfold test
  rw [sum_comm]
  have aux (p : Rot n) :
      ∑ x ∈ T, (if p.val x ∈ A then (1:ℝ) else 0) = (A.card:ℝ) := by
    have eq : T.image p.val = T := eq_of_subset_of_card_le
      (image_subset_iff.mpr (pres p)) (card_image_of_injective _ p.val.injective).symm.le
    have r := sum_image (s:=T) (g:=p.val) (f:=fun x => if x ∈ A then (1:ℝ) else 0) p.val.injective.injOn
    rw [eq, sum_boole, show T.filter (· ∈ A) = A from by
      ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun a => sub a] at r
    exact r.symm
  simp_rw [aux]
  simp

private lemma layer_est (t : ℕ) (ht : t ≤ 4*k) (A T : Finset (Space k))
    (hT : ∀ y, y ∈ T ↔ wt y = t) (sub : A ⊆ T)
    (ind : ∀ y ∈ A, ∀ z ∈ A, hd y z + 4*k < 128*k) :
    (A.card:ℝ) * loss^k ≤ (T.card:ℝ) := by
  obtain ⟨e,he,emb⟩ := layer_map k t ht
  let x₀ : Bit (128*k) := fun _ => false
  have hrot : 0 < (Fintype.card (Rot (128*k)):ℝ) := by
    have : Nonempty (Rot (128*k)) := ⟨⟨Equiv.refl _,rfl,fun _ _ => rfl⟩⟩
    exact_mod_cast Fintype.card_pos
  have sum := test_sum A T sub (fun p x hx =>
    (hT _).mpr ((stable _ _).trans ((hT _).mp hx)))
  have same (x) (hx : x ∈ T) : test A x = test A (e x₀) :=
    common A (((hT _).mp hx).trans (he _).symm)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at sum
  have small (p : Rot (128*k)) :
      (∑ x : Bit (128*k), if p.val (e x) ∈ A then (1:ℝ) else 0) * loss^k ≤
        (Fintype.card (Bit (128*k)):ℝ) := by
    rw [sum_boole]
    apply separated
    intro x hx y hy
    have m := ind _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    rw [p.2.2] at m
    have := emb x y
    omega
  have z : test A (e x₀)*loss^k ≤ (Fintype.card (Rot (128*k)):ℝ) := by
    have tot := sum_le_sum (s:=univ) (fun p _ => small p)
    rw [← sum_mul, sum_comm] at tot
    change (∑ x : Bit (128*k), test A (e x)) * loss^k ≤ _ at tot
    have eq (x : Bit (128*k)) : test A (e x) = test A (e x₀) :=
      common A ((he _).trans (he _).symm)
    simp_rw [eq] at tot
    rw [sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul,card_univ,card_univ,
      mul_assoc,mul_comm (Fintype.card (Rot (128*k)):ℝ)] at tot
    exact le_of_mul_le_mul_left tot (by positivity)
  apply le_of_mul_le_mul_left _ hrot
  rw [← mul_assoc,← sum,mul_assoc,mul_comm (Fintype.card (Rot (128*k)):ℝ)]
  exact mul_le_mul_of_nonneg_left z (by positivity)

private lemma centered (A : Finset (Space k)) (sub : A ⊆ far k 0)
    (ind : ∀ y ∈ A, ∀ z ∈ A, hd y z + 4*k < 128*k) :
    (A.card:ℝ) * loss^k ≤ ((far k 0).card:ℝ) := by
  have cover (X : Finset (Space k)) (hX : X ⊆ far k 0) :
      (X.card:ℝ) = ∑ t ∈ range (4*k+1), ((X.filter fun x => wt x = t).card:ℝ) := by
    have m : (X : Set (Space k)).MapsTo wt (range (4*k+1)) := by
      intro y hy
      apply mem_range.mpr
      have h := far_mem.mp (hX hy)
      have := wt_hd y
      omega
    exact_mod_cast card_eq_sum_card_fiberwise m
  rw [cover A sub, cover (far k 0) (Subset.refl _), sum_mul]
  refine sum_le_sum fun t ht => layer_est t (Nat.lt_succ_iff.mp (mem_range.mp ht)) _ _ ?_ ?_ ?_
  · intro y
    rw [mem_filter,and_iff_right_iff_imp]
    intro e
    apply far_mem.mpr
    have := wt_hd y
    have := mem_range.mp ht
    omega
  · exact fun x hx => mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  · exact fun x hx y hy => ind _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1

theorem far_bound (k : ℕ) (x : Space k) (A : Finset (Space k))
    (sub : A ⊆ far k x) (ind : ∀ y ∈ A, ∀ z ∈ A, hd y z + 4*k < 128*k) :
    (A.card:ℝ) * loss^k ≤ ((far k 0).card:ℝ) := by
  obtain ⟨e,ex,eh⟩ := rebase x
  rw [← card_image_of_injective A e.injective]
  apply centered
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [far_mem,← ex,eh]
    exact far_mem.mp (sub hz)
  · intro y hy z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    rw [eh]
    exact ind _ ha _ hb

end Spin813
end
end

section
noncomputable section
open Finset
namespace Spin813
variable {k : ℕ}

def near (k : ℕ) (x : Space k) := univ.filter fun y => hd x y ≤ 20*k

private lemma repeat_color : ∀ x y a b : Fin 3, diff x y +
    diff a b + diff x a + diff x b + diff y a + diff y b ≤ 5 := by decide

theorem close {x y a b : Space k} (r : b ∈ far k a)
    (u : a ∈ far k x) (v : b ∈ far k x) (w : a ∈ far k y) (z : b ∈ far k y) :
    hd x y ≤ 20*k := by
  have h : hd x y + hd a b + hd x a + hd x b + hd y a + hd y b ≤ 128*k*5 := by
    unfold hd
    simp only [← sum_add_distrib]
    calc
      _ ≤ ∑ _i : Fin (128*k), 5 := sum_le_sum fun _ _ => repeat_color _ _ _ _
      _ = _ := by simp
  simp only [far_mem] at r u v w z
  omega

def deg (k : ℕ) : ℕ := (far k 0).card

theorem far_card (x : Space k) : (far k x).card = deg k := by
  obtain ⟨p,hp,iso⟩ := rebase x
  have e : (far k x).image p = far k 0 := by
    ext y
    obtain ⟨z,rfl⟩ := p.surjective y
    simp only [mem_image,p.injective.eq_iff,exists_eq_right,far_mem]
    rw [← iso x z,hp]
  rw [← card_image_of_injective (far k x) p.injective, e]
  rfl

theorem deg_ge (k : ℕ) : 2^(128*k) ≤ deg k := by
  let f (x : Bit (128*k)) : Space k := fun i => if x i then 1 else 2
  have inj : Function.Injective f := by
    intro x y he
    funext i
    have := congrFun he i
    unfold f at this
    cases hx : x i <;> cases hy : y i <;> simp_all
  have s : univ.image f ⊆ far k 0 := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    apply far_mem.mpr
    have e : wt (f x) = 0 := by
      unfold wt
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      simp only [f]
      split <;> decide
    have := wt_hd (f x)
    omega
  have h := card_le_card s
  rw [card_image_of_injective _ inj,card_univ] at h
  simpa [deg,Bit,Fintype.card_fun] using h

lemma near_small (x : Space k) : (near k x).card ≤ 2^(110*k) := by
  obtain ⟨p,hp,iso⟩ := rebase x
  let r (a : Fin 3) : ℕ := if a = 0 then 8 else 1
  have rs : ∑ a : Fin 3, r a = 10 := by decide
  have low (y : Space k) (hy : y ∈ (near k x).image p) :
      8^(108*k) ≤ ∏ i, r (y i) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have a := (mem_filter.mp hz).2
    have b := wt_hd (p z)
    rw [← hp,iso] at b
    have t : 108*k ≤ wt (p z) := by omega
    calc
      _ ≤ (8:ℕ)^wt (p z) := Nat.pow_le_pow_right (by decide) t
      _ = _ := by
        unfold wt
        rw [← prod_const,prod_filter]
  have all : (near k x).card * 8^(108*k) ≤ 10^(128*k) := by
    calc
      _ = ∑ _y ∈ (near k x).image p, 8^(108*k) := by simp [card_image_of_injective _ p.injective]
      _ ≤ ∑ y ∈ (near k x).image p, ∏ i, r (y i) := sum_le_sum low
      _ ≤ ∑ y : Space k, ∏ i, r (y i) := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← Fintype.sum_pow, rs]
  have big : 10^(128*k) ≤ 2^(110*k) * 8^(108*k) := by
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  exact le_of_mul_le_mul_right (all.trans big) (by positivity)

end Spin813
end
end

section
noncomputable section
open Finset
namespace Spin813
variable {k : ℕ} {U : Type} [Fintype U]

def pre (p : U → Space k) (A : Finset (Space k)) : Finset U :=
  univ.filter fun x => p x ∈ A

structure Balanced (p : U → Space k) (c : ℕ) : Prop where
  two : 2 ≤ c
  lower : ∀ A : Finset (Space k), c * A.card ≤ (pre p A).card
  upper : ∀ A, (pre p A).card ≤ (c+1)*A.card

theorem dyadic (k : ℕ) (hk : 1 ≤ k) :
    ∃ (U : Type) (_ : Fintype U) (p : U → Space k) (c : ℕ),
      Fintype.card U = 2^(208*k) ∧ Balanced p c := by
  let q := 2^(208*k)
  let n := Fintype.card (Space k)
  have size : n = 3^(128*k) := by simp [n]
  have pos : 0 < n := by rw [size]; positivity
  let c := q / n
  have two : 2 ≤ c := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    unfold q
    rw [size, pow_mul, pow_mul]
    calc
      _ ≤ (2:ℕ)^k * (3^128)^k :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hk)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s:=(univ : Finset (Space k))) (n:=Nat.mod q n)
    (by rw [card_univ]; exact (Nat.mod_lt q pos).le)
  let V := (Fin c × Space k) ⊕ S
  let p : V → Space k := Sum.elim Prod.snd Subtype.val
  have count (A : Finset (Space k)) :
      (pre p A).card = c*A.card + (univ.filter fun x : S => x.val ∈ A).card := by
    have e : pre p A = ((univ : Finset (Fin c)) ×ˢ A).disjSum
        (univ.filter fun x : S => x.val ∈ A) := by
      ext x
      cases x with
      | inl y => rw [inl_mem_disjSum]; simp [p,pre]
      | inr y => rw [inr_mem_disjSum]; simp [p,pre]
    rw [e, card_disjSum,card_product,card_univ,Fintype.card_fin]
  refine ⟨V,inferInstance,p,c,?_,two,?_,?_⟩
  · change Fintype.card ((Fin c × Space k) ⊕ S) = q
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,hS,mul_comm]
    exact Nat.div_add_mod q n
  · intro A
    rw [count]
    omega
  · intro A
    rw [count,add_mul,one_mul]
    exact Nat.add_le_add_left (card_le_card_of_injOn Subtype.val
      (fun x hx => (mem_filter.mp hx).2) Subtype.val_injective.injOn) _

theorem loss_bound (k : ℕ) :
    ((2^(208*k):ℕ):ℝ)^((1:ℝ)/72000) ≤ loss^k := by
  have lp := zero_lt_one.trans gain
  have two : 2 ≤ loss^250 := by
    have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1 / 250) 250
    rw [show loss = 1 + 1/250 by norm_num [loss]]
    exact le_trans (by norm_num : (2:ℝ) ≤ 1 + (250:ℕ)*(1/250:ℝ)) h
  push_cast
  calc
    _ ≤ ((loss^250)^(208*k))^((1:ℝ)/72000) :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) two _) (by norm_num)
    _ ≤ loss^k := by
      rw [← pow_mul,← Real.rpow_natCast_mul lp.le,← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le gain.le
      push_cast
      linarith [(Nat.cast_nonneg (α:=ℝ) k)]

lemma near_int (hk : 1 ≤ k) (x : Space k) : 4 * (near k x).card ≤ deg k := by
  calc
    _ ≤ 2^2 * 2^(110*k) := Nat.mul_le_mul_left 4 (near_small x)
    _ ≤ 2^(128*k) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ deg k := deg_ge k

lemma near_cap (hk : 1 ≤ k) (x : Space k) :
    4 * ((near k x).card:ℝ) * loss^k ≤ (deg k:ℝ) := by
  have lp := zero_lt_one.trans gain
  calc
    _ ≤ (2:ℝ)^2 * 2^(110*k) * 2^k := by
      have s : ((near k x).card:ℝ) ≤ 2^(110*k) := by exact_mod_cast near_small x
      rw [show (4:ℝ)=2^2 by norm_num]
      gcongr
      norm_num [loss]
    _ ≤ (2:ℝ)^(128*k) := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by exact_mod_cast deg_ge k

end Spin813
end
end

section
/- A ternary Hamming graph has an almost antipodal binary cube in every
   distance layer. Its near-diameter edges make simultaneous repeated
   triangles force their tips into a small Hamming ball. -/
noncomputable section
namespace Spin813
open PL567 Finset Filter
open scoped Classical
variable {k c : ℕ} {U : Type} {p : U → Space k}

def graph (p : U → Space k) (hk : 1 ≤ k) : SimpleGraph U where
  Adj x y := p y ∈ far k (p x)
  symm := ⟨fun x y h => by rw [far_mem, hd_comm]; exact far_mem.mp h⟩
  loopless := ⟨fun x h => by have := far_mem.mp h; rw [hd_self] at this; omega⟩

variable {hk : 1 ≤ k}

lemma shortD {x y : U} (h : D (graph p hk) x y) : hd (p x) (p y) ≤ 20*k := by
  obtain ⟨a,b,h⟩ := h
  exact close h.root h.xa h.xb h.ya h.yb

theorem safe (p : U → Space k) (hk : 1 ≤ k) : Safe (graph p hk) := by
  constructor
  · intro x y h e
    have h₁ := shortD h
    have h₂ : 128*k ≤ hd (p x) (p y) + 4*k := far_mem.mp e
    omega
  · intro x y z hx hy e
    have h₁ := shortD hx
    have h₂ := shortD hy
    have h₃ := hd_triangle (p x) (p z) (p y)
    rw [hd_comm (p z) (p y)] at h₃
    have h₄ : 128*k ≤ hd (p x) (p y) + 4*k := far_mem.mp e
    omega

lemma aug_mem {x y : U} (e : (aug (graph p hk)).Adj x y) :
    p y ∈ far k (p x) ∨ p y ∈ near k (p x) := by
  cases e with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (mem_filter.mpr ⟨mem_univ _, shortD h⟩)

variable [Fintype U]

lemma lower (bp : Balanced p c) (hk : 1 ≤ k) (s : U) :
    c * deg k ≤ (univ.filter ((graph p hk).Adj s)).card := by
  have e : univ.filter ((graph p hk).Adj s) = pre p (far k (p s)) := by
    ext x; simp only [pre,mem_filter,mem_univ,true_and]; rfl
  rw [e]
  simpa only [far_card] using bp.lower (far k (p s))

lemma count_union (bp : Balanced p c) (X : Finset U) (A B : Finset (Space k))
    (h : ∀ x ∈ X, p x ∈ A ∨ p x ∈ B) :
    X.card ≤ (c+1)*(A.card+B.card) := by
  have sub : X ⊆ pre p (A ∪ B) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, mem_union.mpr (h x hx)⟩
  exact (card_le_card sub).trans ((bp.upper _).trans
    (Nat.mul_le_mul_left _ (card_union_le _ _)))

lemma upper (bp : Balanced p c) (hk : 1 ≤ k) (s : U) :
    (univ.filter ((aug (graph p hk)).Adj s)).card ≤ 2*(c*deg k) := by
  refine (count_union bp _ (far k (p s)) (near k (p s))
    (fun x hx => aug_mem (mem_filter.mp hx).2)).trans ?_
  rw [far_card]
  have h₁ := Nat.mul_le_mul_left (c+1) (near_int hk (p s))
  have h₂ := Nat.mul_le_mul_right (deg k) bp.two
  nlinarith only [h₁,h₂]

lemma local_cap (bp : Balanced p c) (hk : 1 ≤ k) (s : U) (X : Finset U)
    (sub : ∀ u ∈ X, (aug (graph p hk)).Adj s u)
    (ind : ∀ u ∈ X, ∀ v ∈ X, ¬(graph p hk).Adj u v) :
    (X.card:ℝ) ≤ 24*((c * deg k : ℕ):ℝ)*((2^(208*k):ℕ):ℝ)^((-1:ℝ)/72000) := by
  let A := (X.image p) ∩ far k (p s)
  let B := near k (p s)
  have split : X.card ≤ (c+1)*(A.card+B.card) := by
    apply count_union bp
    intro x hx
    exact (aug_mem (sub x hx)).imp_left (fun h =>
      mem_inter.mpr ⟨mem_image_of_mem _ hx,h⟩)
  have hA : (A.card:ℝ) * loss^k ≤ (deg k:ℝ) := by
    apply far_bound k (p s) A inter_subset_right
    intro y hy z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hz).1
    exact lt_of_not_ge (fun e => ind u hu v hv (far_mem.mpr e))
  have hB : 4*(B.card:ℝ) * loss^k ≤ (deg k:ℝ) := near_cap hk (p s)
  have hsum : ((A.card:ℝ)+B.card)*loss^k ≤ 2*(deg k:ℝ) := by
    rw [add_mul]
    linarith [Nat.cast_nonneg (α:=ℝ) (deg k)]
  have hs : (X.card:ℝ) ≤ ((c:ℝ)+1)*(A.card+B.card:ℝ) := by exact_mod_cast split
  have hc : (c:ℝ)+1 ≤ 2*(c:ℝ) := by
    have : (2:ℝ) ≤ c := by exact_mod_cast bp.two
    linarith
  have lp := zero_lt_one.trans gain
  rw [show (-1:ℝ)/72000 = -(1/72000:ℝ) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (X.card:ℝ)*loss^k := mul_le_mul_of_nonneg_left (loss_bound _) (by positivity)
    _ ≤ ((c:ℝ)+1)*((A.card+B.card:ℝ)*loss^k) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ 2*(c:ℝ)*(2*(deg k:ℝ)) := mul_le_mul hc hsum (by positivity) (by positivity)
    _ ≤ _ := by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (Nat.cast_nonneg (α:=ℝ) (deg k))]

theorem seed :
  ∀ᶠ k : ℕ in atTop, let q : ℕ := 2^(208*k);
    ∃ (S : Type) (_ : Fintype S) (G : SimpleGraph S) (D₀ : ℕ),
    Fintype.card S = q ∧ 2 ≤ D₀ ∧ D₀ ≤ q ∧ Safe G ∧
    (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) ∧
    (∀ s, (univ.filter ((aug G).Adj s)).card ≤ 2*D₀) ∧
    (∀ s (X : Finset S), (∀ u ∈ X, (aug G).Adj s u) →
      (∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) →
      (X.card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72000)) := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨U,t,p,c,hq,bp⟩ := dyadic k hk
  have two : 2 ≤ c*deg k := bp.two.trans
    (Nat.le_mul_of_pos_right _ ((by positivity : 0 < (2:ℕ)^(128*k)).trans_le (deg_ge k)))
  have pos : 0 < Fintype.card U := by rw [hq]; positivity
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have high : c * deg k ≤ 2^(208*k) :=
    (lower bp hk x).trans ((card_le_univ _).trans hq.le)
  exact ⟨U,t,graph p hk,c*deg k,hq,two,high,safe p hk,lower bp hk,upper bp hk,local_cap bp hk⟩

end Spin813
end
end

section
namespace PL567

def EverySevenHasTriangle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = 7 → ∃ t ⊆ S, G.IsNClique 3 t

noncomputable def h813 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧ G.cliqueNum = k}

end PL567
end

section
/- For seven vertices, the complement of a graph with no independent triple
   is triangle-free.  If one vertex has at least three non-neighbours they
   form a triangle; among the three remaining neighbours a length-two path
   or an isolated vertex forces a spindle or K₄. Otherwise each non-edge
   has three common neighbours, so is a pair of pages. This argument needs
   no enumeration of labelled graphs. -/
open Finset SimpleGraph
namespace PL567

variable {V : Type} {G : SimpleGraph V} {S : Finset V}

def TripleEdge (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

theorem no_triangle_iff : (¬ ∃ t ⊆ S, Gᶜ.IsNClique 3 t) ↔ TripleEdge G S := by
  classical
  constructor
  · intro h x hx y hy z hz xy xz yz
    by_contra! hn
    apply h
    refine ⟨{x,y,z}, by simp [Finset.insert_subset_iff,hx,hy,hz], ?_, ?_⟩
    · have a := (G.compl_adj x y).mpr ⟨xy,hn.1⟩
      have b := (G.compl_adj x z).mpr ⟨xz,hn.2.1⟩
      have c := (G.compl_adj y z).mpr ⟨yz,hn.2.2⟩
      rw [coe_insert,coe_insert,coe_singleton,isClique_insert,isClique_pair]
      exact ⟨fun _ => c, fun w hw _ => by rcases hw with h|h; exact h.symm ▸ a; exact h.symm ▸ b⟩
    · simp [xy,xz,yz]
  · rintro h ⟨t,ts,ht⟩
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp (show 2 < t.card by rw [ht.2]; decide)
    rcases h x (ts hx) y (ts hy) z (ts hz) xy xz yz with e|e|e
    · exact ((G.compl_adj x y).mp (ht.1 hx hy xy)).2 e
    · exact ((G.compl_adj x z).mp (ht.1 hx hz xz)).2 e
    · exact ((G.compl_adj y z).mp (ht.1 hy hz yz)).2 e

namespace SpinSafe813
variable {x y z w a b c : V}

private lemma no_four (s : Safe G) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c) : False :=
  s.1 (show D G x c from ⟨a,b,ab,xa,xb,ac.symm,bc.symm,xc.ne⟩) xc

private lemma split (s : Safe G) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ya : G.Adj y a) (yb : G.Adj y b) (yc : y ≠ c)
    (p : D G y w) (cov : G.Adj y c ∨ G.Adj w c) : False := by
  have d : D G y c := ⟨a,b,ab,ya,yb,ac.symm,bc.symm,yc⟩
  exact s.2 p.symm d.symm (cov.resolve_left (s.1 d))

private lemma no_couple (s : Safe G) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (wa : w ≠ a) (wb : w ≠ b) (wc : w ≠ c)
    (p : D G y w) (ea : G.Adj y a ∨ G.Adj w a) (eb : G.Adj y b ∨ G.Adj w b)
    (ec : G.Adj y c ∨ G.Adj w c) : False := by
  obtain ya'|wa' := ea
  · obtain yb'|wb' := eb
    · exact split s ab ac bc ya' yb' yc p ec
    obtain yc'|wc' := ec
    · exact split s ac ab bc.symm ya' yc' yb p (Or.inr wb')
    · exact split s bc ab.symm ac.symm wb' wc' wa p.symm (Or.inr ya')
  · obtain yb'|wb' := eb
    · obtain yc'|wc' := ec
      · exact split s bc ab.symm ac.symm yb' yc' ya p (Or.inr wa')
      · exact split s ac ab bc.symm wa' wc' wb p.symm (Or.inr yb')
    · exact split s ab ac bc wa' wb' wc p.symm ec.symm

private lemma isolated_tip (s : Safe G) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (xy : G.Adj x y) (xz : G.Adj x z) (xw : G.Adj x w) (zw : G.Adj z w)
    (xc : x ≠ c) (yc : y ≠ c)
    (ea : G.Adj y a ∨ G.Adj z a ∧ G.Adj w a)
    (eb : G.Adj y b ∨ G.Adj z b ∧ G.Adj w b)
    (zc : G.Adj z c) (wc : G.Adj w c) : False := by
  have ya := ea.resolve_right (fun h => no_four s zw zc wc h.1.symm h.2.symm ac)
  have yb := eb.resolve_right (fun h => no_four s zw zc wc h.1.symm h.2.symm bc)
  have d : D G y c := ⟨a,b,ab,ya,yb,ac.symm,bc.symm,yc⟩
  exact s.2 (show D G x c from ⟨z,w,zw,xz,xw,zc.symm,wc.symm,xc⟩) d xy

open scoped Classical
private lemma missing (s : Safe G) (hd : TripleEdge G S) (hs : S.card = 7)
    (x : V) (hx : x ∈ S) :
    (S.filter fun u => x ≠ u ∧ ¬G.Adj x u).card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ane,anc,bnc⟩ := two_lt_card.mp big
  obtain ⟨ha,xa,hxa⟩ := mem_filter.mp ha
  obtain ⟨hb,xb,hxb⟩ := mem_filter.mp hb
  obtain ⟨hc,xc,hxc⟩ := mem_filter.mp hc
  have ab := ((hd x hx a ha b hb xa xb ane).resolve_left hxa).resolve_left hxb
  have ac := ((hd x hx a ha c hc xa xc anc).resolve_left hxa).resolve_left hxc
  have bc := ((hd x hx b hb c hc xb xc bnc).resolve_left hxb).resolve_left hxc
  let T := S \ {x,a,b,c}
  have hT : T.card = 3 := by
    have hsub : ({x,a,b,c} : Finset V) ⊆ S :=
      by simp [Finset.insert_subset_iff,hx,ha,hb,hc]
    unfold T
    rw [card_sdiff_of_subset hsub,hs]
    simp [xa,xb,xc,ane,anc,bnc]
  have tip (u : V) (hu : u ∈ T) :
      u ∈ S ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ G.Adj x u := by
    simp only [T,mem_sdiff,mem_insert,mem_singleton,not_or] at hu
    obtain ⟨uS,ux,ua,ub,uc⟩ := hu
    refine ⟨uS,ua,ub,uc,?_⟩
    by_contra e
    exact no_four s ab ac bc
      (((hd x hx u uS a ha (Ne.symm ux) xa ua).resolve_left e).resolve_left hxa)
      (((hd x hx u uS b hb (Ne.symm ux) xb ub).resolve_left e).resolve_left hxb)
      (((hd x hx u uS c hc (Ne.symm ux) xc uc).resolve_left e).resolve_left hxc)
  have cover (u v : V) (hu : u ∈ T) (hv : v ∈ T) (uv : u ≠ v) (e : ¬G.Adj u v) :
      (G.Adj u a ∨ G.Adj v a) ∧ (G.Adj u b ∨ G.Adj v b) ∧ (G.Adj u c ∨ G.Adj v c) := by
    obtain ⟨uS,ua,ub,uc,_⟩ := tip u hu
    obtain ⟨vS,va,vb,vc,_⟩ := tip v hv
    exact ⟨(hd u uS v vS a ha uv ua va).resolve_left e,
      (hd u uS v vS b hb uv ub vb).resolve_left e,
      (hd u uS v vS c hc uv uc vc).resolve_left e⟩
  have iso (u v r : V) (hu : u ∈ T) (hv : v ∈ T) (hr : r ∈ T)
      (uv : u ≠ v) (ur : u ≠ r) (ev : ¬G.Adj u v) (er : ¬G.Adj u r)
      (vr : G.Adj v r) : False := by
    obtain ⟨_,ua,ub,uc,xu⟩ := tip u hu
    have xv := (tip v hv).2.2.2.2
    have xr := (tip r hr).2.2.2.2
    obtain ⟨p,q,t⟩ := cover u v hu hv uv ev
    obtain ⟨p',q',t'⟩ := cover u r hu hr ur er
    have ea := or_and_left.mpr ⟨p,p'⟩
    have eb := or_and_left.mpr ⟨q,q'⟩
    have ec := or_and_left.mpr ⟨t,t'⟩
    by_cases e : G.Adj u a
    · by_cases f : G.Adj u b
      · have d := ec.resolve_left (no_four s ab ac bc e f)
        exact isolated_tip s ab ac bc xu xv xr vr xc uc ea eb d.1 d.2
      have d := eb.resolve_left f
      exact isolated_tip s ac ab bc.symm xu xv xr vr xb ub ea ec d.1 d.2
    have d := ea.resolve_left e
    exact isolated_tip s bc ab.symm ac.symm xu xv xr vr xa ua eb ec d.1 d.2
  have finish (u v r : V) (hu : u ∈ T) (hv : v ∈ T) (hr : r ∈ T)
      (uv : u ≠ v) (ur : u ≠ r) (vr : v ≠ r) (e : ¬G.Adj u v) : False := by
    obtain ⟨uS,ua,ub,uc,xu⟩ := tip u hu
    obtain ⟨vS,va,vb,vc,xv⟩ := tip v hv
    obtain ⟨rS,_,_,_,xr⟩ := tip r hr
    have ed := (hd u uS v vS r rS uv ur vr).resolve_left e
    by_cases f : G.Adj u r
    · by_cases g : G.Adj v r
      · obtain ⟨p,q,t⟩ := cover u v hu hv uv e
        exact no_couple s ab ac bc ua ub uc va vb vc
          ⟨x,r,xr,xu.symm,f,xv.symm,g,uv⟩ p q t
      exact iso v u r hv hu hr uv.symm vr (fun l => e l.symm) g f
    exact iso u v r hu hv hr uv ur e f (ed.resolve_left f)
  obtain ⟨y,hy,z,hz,w,hw,yz,yw,zw⟩ := two_lt_card.mp (show 2 < T.card by omega)
  by_cases e : G.Adj y z
  · by_cases f : G.Adj y w
    · exact finish z w y hz hw hy zw yz.symm yw.symm
        (fun g => no_four s e f g (tip y hy).2.2.2.2 (tip z hz).2.2.2.2 (tip w hw).2.2.2.2)
    exact finish y w z hy hw hz yw yz zw.symm f
  exact finish y z w hy hz hw yz yw zw e

private lemma pair_edge (hd : TripleEdge G S) (hs : S.card = 7) (T U : Finset V)
    (ht : T.card ≤ 2) (hu : U.card ≤ 2) :
    ∃ x ∈ S, ∃ y ∈ S, x ∉ T ∪ U ∧ y ∉ T ∪ U ∧ G.Adj x y := by
  have hcard : 2 < (S \ (T ∪ U)).card := by
    have h := card_union_le T U
    have h' := le_card_sdiff (T ∪ U) S
    omega
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp hcard
  obtain ⟨aS,at'⟩ := mem_sdiff.mp ha
  obtain ⟨bS,bt'⟩ := mem_sdiff.mp hb
  obtain ⟨cS,ct'⟩ := mem_sdiff.mp hc
  rcases hd a aS b bS c cS ab ac bc with e|e|e
  · exact ⟨a,aS,b,bS,at',bt',e⟩
  · exact ⟨a,aS,c,cS,at',ct',e⟩
  · exact ⟨b,bS,c,cS,bt',ct',e⟩

private lemma contradiction (s : Safe G) (hd : TripleEdge G S) (hs : S.card = 7) : False := by
  let B := fun x => S.filter fun y => x ≠ y ∧ ¬ G.Adj x y
  have isadj (x : V) {u : V} (hu : u ∈ S) (h : u ∉ B x) (n : u ≠ x) : G.Adj x u := by
    by_contra e
    exact h (mem_filter.mpr ⟨hu,n.symm,e⟩)
  have pages (x y : V) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (h : ¬G.Adj x y) :
      D G x y := by
    obtain ⟨a,ha,b,hb,ha',hb',ab⟩ := pair_edge hd hs (B x) (B y)
      (missing s hd hs x hx) (missing s hd hs y hy)
    have xB : x ∈ B y := mem_filter.mpr ⟨hx,ne.symm,fun e => h e.symm⟩
    have yB : y ∈ B x := mem_filter.mpr ⟨hy,ne,h⟩
    simp only [mem_union,not_or] at ha' hb'
    exact ⟨a,b,ab,isadj x ha ha'.1 (fun e => ha'.2 (e.symm ▸ xB)),
      isadj x hb hb'.1 (fun e => hb'.2 (e.symm ▸ xB)),
      isadj y ha ha'.2 (fun e => ha'.1 (e.symm ▸ yB)),
      isadj y hb hb'.2 (fun e => hb'.1 (e.symm ▸ yB)),ne⟩
  have few (x : V) (hx : x ∈ S) : (insert x (B x)).card ≤ 2 := by
    have l : (B x).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro y hy z hz
      obtain ⟨hy,xy,ey⟩ := mem_filter.mp hy
      obtain ⟨hz,xz,ez⟩ := mem_filter.mp hz
      by_contra yz
      exact s.2 (pages x y hx hy xy ey).symm (pages x z hx hz xz ez).symm
        (((hd x hx y hy z hz xy xz yz).resolve_left ey).resolve_left ez)
    exact (card_insert_le x (B x)).trans (Nat.succ_le_succ l)
  obtain ⟨x,hx,y,hy,_,_,xy⟩ := pair_edge hd hs ∅ ∅ (by simp) (by simp)
  obtain ⟨a,ha,b,hb,ha',hb',ab⟩ := pair_edge hd hs (insert x (B x)) (insert y (B y))
    (few x hx) (few y hy)
  simp only [mem_union,mem_insert,not_or] at ha' hb'
  exact no_four s xy (isadj x ha ha'.1.2 ha'.1.1) (isadj y ha ha'.2.2 ha'.2.1)
    (isadj x hb hb'.1.2 hb'.1.1).symm (isadj y hb hb'.2.2 hb'.2.1).symm ab.symm

end SpinSafe813

theorem Safe.seven (s : Safe G) (hs : S.card = 7) : ∃ t ⊆ S, Gᶜ.IsNClique 3 t := by
  by_contra h
  exact SpinSafe813.contradiction s (no_triangle_iff.mp h) hs

end PL567
end
