import Conjectures.Erdos.P124.Part38
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPHshResidue
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

variable {f g : epfR → ℤ}

lemma eh_div_sub (he : z ≡ z' [ZMOD (b:ℤ)^j]) :
    (b:ℤ)^j*(z'/(b:ℤ)^j-z/(b:ℤ)^j) = z'-z := by
  change z % (b:ℤ)^j = z' % (b:ℤ)^j at he
  rw [mul_sub]
  linarith only [Int.emod_add_mul_ediv z ((b:ℤ)^j),Int.emod_add_mul_ediv z' ((b:ℤ)^j),he]

lemma eh_div_dot (hb : 2 ≤ b) (h : ehZ c f = ehZ c g)
    (he : ∀ i, g i ≡ f i [ZMOD (b:ℤ)^j]) :
    ehZ c (fun i => f i/(b:ℤ)^j-g i/(b:ℤ)^j) = 0 := by
  apply mul_left_cancel₀ (by positivity : (b:ℤ)^j ≠ 0)
  rw [ehZ,mul_sum,mul_zero]
  have hh (i : epfR) := eh_div_sub (he i)
  simp_rw [←mul_assoc,hh,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr h

lemma eh_unlock (hb : 2 ≤ b) (hB : b ∈ B) (hR : 0 < R)
    (hl : ehLock B W D R c)
    (hf : ∀ i, ∃ z ∈ ehPacked W D R b, f i / (b:ℤ)^j ≡ z [ZMOD (b:ℤ)^R])
    (hg : ∀ i, ∃ z ∈ ehPacked W D R b, g i / (b:ℤ)^j ≡ z [ZMOD (b:ℤ)^R])
    (h : ehZ c f = ehZ c g) (he : ∀ i, g i ≡ f i [ZMOD (b:ℤ)^j]) :
    ∀ i, g i/(b:ℤ)^j ≡ f i/(b:ℤ)^j [ZMOD (b:ℤ)] := by
  choose F hF hF' using hf
  choose G hG hG' using hg
  have hc : F-G ∈ ehChanges W D R b := mem_image.mpr
    ⟨(F,G),mem_product.mpr ⟨Fintype.mem_piFinset.mpr hF,Fintype.mem_piFinset.mpr hG⟩,rfl⟩
  let T (i : epfR) := f i/(b:ℤ)^j-g i/(b:ℤ)^j
  have ht (i : epfR) : T i ≡ (F-G) i [ZMOD (b:ℤ)^R] := (hF' i).sub (hG' i)
  have hz : ehZ c T ≡ ehZ c (F-G) [ZMOD (b:ℤ)^R] :=
    Int.ModEq.sum fun i _ => (ht i).mul_right (c i)
  have hh := hl b hB _ hc (hz.dvd_iff.mp (by rw [show ehZ c T = 0 from eh_div_dot hb h he]; simp))
  intro i
  exact Int.modEq_iff_dvd.mpr
    ((Int.ModEq.of_dvd (dvd_pow_self _ hR.ne') (ht i)).dvd_iff.mpr (hh i))

lemma eh_decode (hb : 2 ≤ b) (hB : b ∈ B) (hR : 0 < R) (hw : b ≤ W)
    (hl : ehLock B W D R c) {X Y : epfR → ℝ}
    (hf : ∀ i, epfSupport B u v (X i) ⊆ U)
    (hg : ∀ i, epfSupport B u v (Y i) ⊆ U)
    (hf' : ∀ i, f i = epfRayWord b u v (X i)) (hg' : ∀ i, g i = epfRayWord b u v (Y i))
    (h : ehZ c f = ehZ c g)
    (hn : ∀ j ∈ ehMark U u v b D R, ∀ i, g i/(b:ℤ)^j ≡ f i/(b:ℤ)^j [ZMOD (b:ℤ)])
    (ht : ∀ i, g i/(b:ℤ)^(epfRadLen b u v) = f i/(b:ℤ)^(epfRadLen b u v)) :
    f = g := by
  have he (j) (hj : j ≤ epfRadLen b u v) : ∀ i, g i ≡ f i [ZMOD (b:ℤ)^j] := by
    induction j with
    | zero => intro i; rw [pow_zero,Int.modEq_iff_dvd]; simp
    | succ j ih =>
      have he := ih (by omega)
      have hd : ∀ i, g i/(b:ℤ)^j ≡ f i/(b:ℤ)^j [ZMOD (b:ℤ)] := by
        by_cases hu : j ∈ ehMark U u v b D R
        · exact hn j hu
        apply eh_unlock hb hB hR hl _ _ h he
        · intro i
          rw [hf']
          exact eh_coupon hb hB hw hR hj hu (hf i)
        intro i
        rw [hg']
        exact eh_coupon hb hB hw hR hj hu (hg i)
      intro i
      rw [Int.modEq_iff_dvd,←eh_div_sub (he i),pow_succ]
      exact mul_dvd_mul (dvd_refl _) (hd i).dvd
  funext i
  have hh := eh_div_sub (he _ le_rfl i)
  rw [ht,sub_self,mul_zero,eq_comm,sub_eq_zero] at hh
  exact hh

end EPHshResidue

section EPHshEnds
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

noncomputable def ehEndSum (c : epfR → ℕ) (b u : ℕ) (Y : epfR → ℝ) :=
  ehZ c (fun i => epfRound ((epfQ b u:ℝ) * Y i))

variable {X Y : epfR → ℝ}

lemma eh_end_err (c : epfR → ℕ) (b u : ℕ) (Y : epfR → ℝ) :
    |(epfQ b u:ℝ) * epgScalar c Y - ehEndSum c b u Y| ≤ (∑ i, (c i:ℝ))/2 := by
  unfold ehEndSum ehZ epgScalar
  push_cast
  rw [mul_sum,←sum_sub_distrib,sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_left (epfRound_err ((epfQ b u:ℝ)*Y i))
    (Nat.cast_nonneg (α:=ℝ) (c i))
  rw [show (epfQ b u:ℝ)*(c i*Y i) - epfRound ((epfQ b u:ℝ)*Y i)*(c i:ℝ) =
    (c i:ℝ)*((epfQ b u:ℝ)*Y i - epfRound ((epfQ b u:ℝ)*Y i)) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

lemma eh_end_close (hb : 2 ≤ b) (hw : b ≤ W) (h : epfSTag c u X = epfSTag c u Y) :
    ehEndSum c b u X - ehEndSum c b u Y ∈
      Icc (-((W+∑ i, c i:ℕ):ℤ)) ((W+∑ i,c i:ℕ):ℤ) := by
  have he := epf_floor_tag_span (x:=epgScalar c X) (y:=epgScalar c Y) h
  have hh : |(epfQ b u:ℝ)*(epgScalar c X-epgScalar c Y)| ≤ W := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (epfQ_lt_real hb u).le (abs_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm ((2:ℝ)^u)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) he).trans (by exact_mod_cast hw)
  have he' : |(ehEndSum c b u X:ℝ) - ehEndSum c b u Y| ≤ W + ∑ i,(c i:ℝ) := by
    obtain ⟨hl,hr⟩ := abs_le.mp hh
    obtain ⟨hl',hr'⟩ := abs_le.mp (eh_end_err c b u X)
    obtain ⟨hl'',hr''⟩ := abs_le.mp (eh_end_err c b u Y)
    rw [abs_le]
    constructor <;> linarith
  rw [mem_Icc,←abs_le]
  exact_mod_cast he'

lemma eh_z_record (hu : u ≤ v) (c : epfR → ℕ) (b : ℕ) (X : epfR → ℝ) :
    ehZ c (fun i => epfRayWord b u v (X i)) =
      ehEndSum c b v X - (b:ℤ)^epfRadLen b u v * ehEndSum c b u X := by
  simp only [ehZ,ehEndSum,epf_rayword_formula hu,sub_mul,sum_sub_distrib,mul_sum,←mul_assoc]

end EPHshEnds

section EPHshTicket
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

def ehZone (W : ℕ) := Icc (-(W:ℤ)) (W:ℤ)

abbrev ehKey (S : Finset ℕ) := ℤ × ℤ × (epfR → ℤ) × (S → epfR → ℤ)

noncomputable def ehKeys (S : Finset ℕ) (W A : ℕ) : Finset (ehKey S) :=
  ehZone A ×ˢ ehZone A ×ˢ Fintype.piFinset (fun _ : epfR => ehZone 2) ×ˢ
    Fintype.piFinset (fun _ : S => Fintype.piFinset (fun _ : epfR => ehZone W))

noncomputable def ehTicket (c : epfR → ℕ) (b u v : ℕ) (S : Finset ℕ)
    (X Y : epfR → ℝ) : ehKey S :=
  (ehEndSum c b u X - ehEndSum c b u Y, ehEndSum c b v X - ehEndSum c b v Y,
    (fun i => epfRayWord b u v (X i)/(b:ℤ)^(epfRadLen b u v)),
    (fun j i => (epfRayWord b u v (X i)/(b:ℤ)^j.val) % b))

variable {X Y Z : epfR → ℝ}

structure ehHit {α : Type} (T : Finset α) (x : α) : Prop where
  mem : x ∈ T

lemma eh_ticket (hb : 2 ≤ b) (hw : b ≤ W) (S : Finset ℕ)
    (h : epfSTag c u X = epfSTag c u Y) (h' : epfSTag c v X = epfSTag c v Y) :
    ehHit (ehKeys S W (W+∑ i,c i)) (ehTicket c b u v S X Y) := by
  constructor
  simp only [ehTicket,ehKeys,mem_product,Fintype.mem_piFinset]
  refine ⟨eh_end_close hb hw h,eh_end_close hb hw h',fun i => ?_,fun j i => ?_⟩
  · exact eh_floor hb (epfQIdx b u) (epfRadLen b u v) (X i)
  let z := epfRayWord b u v (X i)/(b:ℤ)^j.val
  change z % (b:ℤ) ∈ ehZone W
  exact mem_Icc.mpr ⟨(by omega : -(W:ℤ) ≤ 0).trans (Int.emod_nonneg _ (by omega)),
    (Int.emod_lt_of_pos _ (by omega : (0:ℤ) < b)).le.trans (by omega)⟩

lemma eh_ticket_unique (hb : 2 ≤ b) (hB : b ∈ B) (hR : 0 < R) (hw : b ≤ W)
    (hl : ehLock B W D R c) (hu : u ≤ v)
    (hx : ∀ i, epfSupport B u v (X i) ⊆ U) (hy : ∀ i, epfSupport B u v (Y i) ⊆ U)
    (ht : ehTicket c b u v (ehMark U u v b D R) X Z =
      ehTicket c b u v (ehMark U u v b D R) Y Z) :
    (fun i => epfRayWord b u v (X i)) = (fun i => epfRayWord b u v (Y i)) := by
  simp only [ehTicket,Prod.mk.injEq,sub_left_inj] at ht
  apply eh_decode hb hB hR hw hl hx hy (fun i => rfl) (fun i => rfl)
  · rw [eh_z_record hu,eh_z_record hu,ht.1,ht.2.1]
  · intro j hj i
    exact congrFun (congrFun ht.2.2.2.symm ⟨j,hj⟩) i
  exact fun i => congrFun ht.2.2.1.symm i

lemma eh_zone (A : ℕ) : (ehZone A).card = 2*A+1 := by rw [ehZone,Int.card_Icc]; omega

lemma eh_size (S : Finset ℕ) (W A : ℕ) :
    (ehKeys S W A).card = (2*A+1)*((2*A+1)*(5^12*((2*W+1)^12)^S.card)) := by
  simp [ehKeys,card_product,Fintype.card_piFinset,eh_zone,epfR]

end EPHshTicket

section EPHshMoney
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

def ehFlat (A : ℕ) := (2*A+1)*((2*A+1)*5^12)
def ehUnit (W : ℕ) := (2*W+1)^12

lemma eh_fee {S : Finset ℕ} (W A : ℕ) :
    ((ehKeys S W A).card:ℝ) ≤ Real.exp (ehFlat A + ehUnit W*(S.card:ℝ)) := by
  have he : (ehKeys S W A).card = ehFlat A * (ehUnit W)^S.card := by
    rw [eh_size,ehFlat,ehUnit]; ring
  rw [he,Nat.cast_mul,Nat.cast_pow,Real.exp_add,mul_comm (ehUnit W:ℝ),Real.exp_nat_mul]
  have h (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  exact mul_le_mul (h _) (pow_le_pow_left₀ (by positivity) (h _) _) (by positivity)
    (Real.exp_pos _).le

noncomputable def ehPrice (W A R : ℕ) : ℝ := ehFlat A + ehUnit W*(R:ℝ)
noncomputable def ehFine (W D : ℕ) : ℝ := (ehUnit W:ℝ)*(2*D*W)

lemma eh_bound (hb : 2 ≤ b) (hw : b ≤ W) (hR : 0 < R) (hD : 1 ≤ D)
    (hg : 2*(D:ℝ)*(W:ℝ)*γ ≤ 1) (hJ : J ≤ R) (ho : epfOrdinary U V u v J γ)
    (hg' : 0 ≤ γ) (A : ℕ) :
    ((ehKeys (ehMark U u v b D R) W A).card:ℝ) ≤
      Real.exp (ehPrice W A R + ehFine W D * epfCount V u v) := by
  apply (eh_fee W A).trans
  apply Real.exp_le_exp.mpr
  have hv := epf_count_nonneg V u v
  have hg₀ : 2*(D:ℝ)*(b:ℝ)*γ ≤ 1 := le_trans (by gcongr) hg
  have hs : ((ehMark U u v b D R).card:ℝ) ≤ R + 2*D*W*epfCount V u v :=
    (eh_count hb hR hD hg₀ hJ ho hg').trans (by gcongr)
  unfold ehPrice ehFine
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (ehUnit W))]

lemma eh_finite {α β κ : Type} [Nonempty α] (P : α → Prop) (F : α → β) (g : α → κ)
    (T : Finset κ) (ht : ∀ x, P x → g x ∈ T)
    (hi : ∀ x, P x → ∀ y, P y → g x = g y → F x = F y) :
    ∃ S : Finset β, S.card ≤ T.card ∧ ∀ x, P x → F x ∈ S := by
  have hh (t : κ) : ∃ x, (∃ y, P y ∧ g y = t) → P x ∧ g x = t := by
    by_cases h : ∃ y, P y ∧ g y = t
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary _,fun h' => (h h').elim⟩
  choose X hX using hh
  refine ⟨T.image (F ∘ X),card_image_le,fun x hx => ?_⟩
  obtain ⟨hs,he⟩ := hX (g x) ⟨x,hx,rfl⟩
  exact mem_image.mpr ⟨g x,ht _ hx,hi _ hs _ hx he⟩

end EPHshMoney

section EPHshBook
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v t k j l R M J W : ℕ} {x y : ℝ} {z z' : ℤ}
    {U V : Finset ℕ} {γ δ τ : ℝ} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
variable {D : ℕ}

def ehArgs (B U : Finset ℕ) (u v : ℕ) (c : epfR → ℕ) (z z' : ℤ)
    (X : epfR → ℝ) :=
  (∀ i, epfSupport B u v (X i) ⊆ U) ∧ epfSTag c u X = z ∧ epfSTag c v X = z'

lemma eh_pi {κ : B → Type} (T : ∀ b : B, Finset (κ b)) {X : ℝ}
    (h : ∀ b, ((T b).card:ℝ) ≤ Real.exp X) :
    ((Fintype.piFinset T).card:ℝ) ≤ Real.exp (B.card*X) := by
  rw [Fintype.card_piFinset,Nat.cast_prod,Real.exp_nat_mul,←Fintype.card_coe,
    ←card_univ,←prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun b _ => h b)

lemma eh_finite_real {α β κ : Type} [Nonempty α] (P : α → Prop) (F : α → β) (g : α → κ)
    (T : Finset κ) {r : ℝ} (hb : (T.card:ℝ) ≤ r)
    (ht : ∀ x, P x → ehHit T (g x))
    (hi : ∀ x, P x → ∀ y, P y → g x = g y → F x = F y) :
    ∃ S : Finset β, (S.card:ℝ) ≤ r ∧ ∀ x, P x → F x ∈ S := by
  obtain ⟨I,hI,hI'⟩ := eh_finite P F g T (fun x hx => (ht x hx).mem) hi
  exact ⟨I,(Nat.cast_le.mpr hI).trans hb,hI'⟩

lemma eh_tag_hit (hb : 2 ≤ b) (hw : b ≤ W) (S : Finset ℕ)
    (Y : epfR → ℝ) (hy : ehArgs B U u v c z z' Y) :
    ∀ X, ehArgs B U u v c z z' X → ehHit (ehKeys S W (W+∑ i,c i)) (ehTicket c b u v S X Y) := by
  intro X hx
  have he : epfSTag c u X = epfSTag c u Y := hx.2.1.trans hy.2.1.symm
  have he' : epfSTag c v X = epfSTag c v Y := hx.2.2.trans hy.2.2.symm
  exact eh_ticket hb hw S he he'

lemma eh_single (hb : 2 ≤ b) (hb' : b ∈ B) (hw : b ≤ W)
    (hR : 0 < R) (hD : 1 ≤ D) (hg : 2*(D:ℝ)*(W:ℝ)*γ ≤ 1) (hg' : 0 ≤ γ)
    (hJ : J ≤ R) (hl : ehLock B W D R c)
    (hu : u ≤ v) (ho : epfOrdinary U V u v J γ) (z z' : ℤ)
    (Y : epfR → ℝ) (hy : ehArgs B U u v c z z' Y) :
    ∃ I : Finset (epfR → ℤ),
      (I.card:ℝ) ≤ Real.exp (ehPrice W (W+∑ i,c i) R + ehFine W D * epfCount V u v) ∧
      ∀ X, ehArgs B U u v c z z' X → (fun i => epfRayWord b u v (X i)) ∈ I := by
  refine eh_finite_real (ehArgs B U u v c z z') (fun X i => epfRayWord b u v (X i))
    (fun X => ehTicket c b u v (ehMark U u v b D R) X Y)
    (ehKeys (ehMark U u v b D R) W (W+∑ i,c i))
    (eh_bound hb hw hR hD hg hJ ho hg' (W+∑ i,c i))
    (eh_tag_hit hb hw (ehMark U u v b D R) Y hy) ?_
  · intro X hx Z hz he
    exact eh_ticket_unique (Z:=Y) (X:=X) (Y:=Z) (b:=b) (U:=U) hb hb' hR hw hl hu hx.1 hz.1 he

lemma eh_book (hb : ∀ b ∈ B, 2 ≤ b) (hw : ∀ b ∈ B, b ≤ W)
    (hR : 0 < R) (hD : 1 ≤ D) (hg : 2*(D:ℝ)*(W:ℝ)*γ ≤ 1) (hg' : 0 ≤ γ)
    (hJ : J ≤ R) (hl : ehLock B W D R c)
    (hu : u ≤ v) (ho : epfOrdinary U V u v J γ) (z z' : ℤ)
    (Y : epfR → ℝ) (hy : ehArgs B U u v c z z' Y) :
    ∃ I : Finset (epfR × B → ℤ),
      (I.card:ℝ) ≤ Real.exp (B.card*(ehPrice W (W+∑ i,c i) R + ehFine W D * epfCount V u v)) ∧
      ∀ X, ehArgs B U u v c z z' X → epfRayRecord B u v X ∈ I := by
  choose T hT hm using fun b : B => eh_single (hb _ b.2) b.2 (hw _ b.2) hR hD hg hg' hJ hl hu ho z z' Y hy
  let F (f : B → epfR → ℤ) (x : epfR × B) := f x.2 x.1
  refine ⟨(Fintype.piFinset T).image F,(Nat.cast_le.mpr card_image_le).trans ?_,fun X hx => ?_⟩
  · exact eh_pi (B:=B) (κ:=fun _ => epfR → ℤ) T hT
  · refine mem_image.mpr ⟨fun (b : B) i => epfRayWord b u v (X i),?_,rfl⟩
    exact Fintype.mem_piFinset.mpr fun b => hm b X hx

lemma eh_decode_at (hb : ∀ b ∈ B, 2 ≤ b) (hw : ∀ b ∈ B, b ≤ W)
    (hR : 0 < R) (hD : 1 ≤ D) (hg : 2*(D:ℝ)*(W:ℝ)*γ ≤ 1) (hg' : 0 ≤ γ)
    (hJ : J ≤ R) (hl : ehLock B W D R c) :
    epfDecodeAt B c J γ (B.card*ehFine W D) := by
  let A : ℝ := B.card*ehPrice W (W+∑ i,c i) R
  refine ⟨max 1 A,le_max_left _ _,fun {U V u v} hu ho z z' => ?_⟩
  by_cases he : ∃ Y, ehArgs B U u v c z z' Y
  · obtain ⟨Y,hy⟩ := he
    obtain ⟨I,hI,hi⟩ := eh_book hb hw hR hD hg hg' hJ hl hu ho z z' Y hy
    refine ⟨I,hI.trans (Real.exp_le_exp.mpr ?_),fun X hx h h' => hi X ⟨hx,h,h'⟩⟩
    rw [mul_add,←mul_assoc]
    exact add_le_add (le_max_right _ _) le_rfl
  exact ⟨∅,by simp [Real.exp_nonneg],fun X hx h h' => (he ⟨X,hx,h,h'⟩).elim⟩

theorem eh_decoder (hb : epfModel B p) : epfDecoder B := by
  have hB : 0 < B.card := by
    have hh := hb.gcd
    by_contra! h
    rw [card_eq_zero.mp (by omega : B.card = 0)] at hh
    simp at hh
  let W := B.sup id + 2
  have hw : ∀ b ∈ B, b ≤ W := fun b h => (le_sup (f:=id) h).trans (Nat.le_add_right _ _)
  have hW : 0 < W := by unfold W; omega
  obtain ⟨D,hD,hh⟩ := eh_lock hb.radix W
  let γ := 1/(2*(D:ℝ)*W)
  have hg : 0 < γ := by unfold γ; positivity
  have hd : 0 < ehFine W D := by unfold ehFine ehUnit; positivity
  refine ⟨γ,B.card*ehFine W D,hg,by positivity,fun J => ?_⟩
  obtain ⟨R,hr,hJ,M,hM,w,he⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop J).and hh)).exists
  exact ⟨M,hM,w,fun c hc => eh_decode_at hb.radix hw hr hD (by unfold γ; field_simp; exact le_rfl)
    hg.le hJ (he c hc)⟩

end EPHshBook

section EPFLiftQuiet
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

def epfGuarded (U W : Finset ℕ) (u v R : ℕ) :=
  ∀ s, u ≤ s → s < v → s ∉ W → s+R ≤ v ∧ ∀ i, s ≤ i → i < s+R → i ∉ U

def epfGuardLen (H J : ℕ) := 2*H+2*J+16

lemma epf_shadow_quiet (hb : epfBounded B J) (hv : v ≤ m)
    (ht : epLaw.epfWireHat hm (epfShadowMask B L m u v H J Y).p (epfDMask T) ≠ 0)
    (i : epfR) (b : B) {s r : ℕ} (hu : u ≤ s) (hs : s ≤ r) (hr : r ≤ v) :
    epfLen ((epfQ b s:epfG m)*T (.inr (i,b))) ≤ (2:ℝ)^(m-(r-s)+(2*H+10)+J) :=
  epf_quiet_pull (hb _ b.2).1 (hb _ b.2).2 hu hs hr hv
    (by simpa only [add_assoc,epfDMask] using epf_weave_silent hv ht (i,b))

lemma epf_len_sign_shift (q x y : epfG m) (j : epfR) :
    epfLen (q*x) ≤ epfLen (q*(x+epfSign j y)) + epfLen (q*y) := by
  have hh := epf_len_sub (q*(x+epfSign j y)) (q*epfSign j y)
  rw [mul_add,add_sub_cancel_right] at hh
  by_cases h : j.val < 6 <;>
    simpa only [epfSign,h,if_true,if_false,mul_add,mul_neg,epf_len_neg] using hh

lemma epf_lift_quiet (hb : epfBounded B J) (hv : v ≤ m)
    (hU : epfGuarded U W u v (epfGuardLen H J))
    (hf : epfAllQuiet B u v m J H U (epfDDigit T e))
    (ht : epLaw.epfWireHat hm (epfShadowMask B L m u v H J Y).p (epfDMask T) ≠ 0) :
    epfSupport B u v (epfAngle (T (.inl e))) ⊆ W := by
  intro s h
  obtain ⟨hl,b,hb',n,rfl,hd⟩ := mem_filter.mp h
  obtain ⟨hu,hs⟩ := mem_Ico.mp hl
  by_contra hn
  obtain ⟨hr,hh⟩ := hU _ hu hs hn
  let q : B := ⟨b,hb'⟩
  let t := epfTime b n
  let r := t+epfGuardLen H J
  have hs' : t ≤ r := Nat.le_add_right _ _
  have h₁ := hf t r hu hs' hr hh q
  have h₂ := epf_shadow_quiet hb hv ht e.1 q hu hs' hr
  have h₃ : epfLen ((epfQ b t:epfG m)*T (.inl e)) ≤
      (2:ℝ)^(m-(r-t)+(2*H+10)+J+1) := by
    refine (epf_len_sign_shift _ _ (T (.inr (e.1,q))) e.2).trans
      ((add_le_add h₁ h₂).trans_eq ?_)
    rw [pow_succ];ring
  have h₄ := (epf_fire_scale (hb _ hb').1 (hb _ hb').2 (le_refl t) hd).trans
    (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [← pow_add,← pow_add] at h₄
  have h₅ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h₄
  unfold r t epfGuardLen at *
  omega

end EPFLiftQuiet

section EPFAlias
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

lemma epf_band_level (hu : u+10 ≤ m) :
    (2:ℕ)*2^(m-u-10)*2^u ≤ 2^m := by
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma epf_alias_level (hu : u+10 ≤ m) (hb : 2 ≤ b) (hb' : b ≤ 2^7)
    (hx : epfLen x ≤ 2*((↑(2^(m-u-10):ℕ)):ℝ)) :
    epfLen ((epfQ b u:epfG m)*x) = epfQ b u*epfLen x := by
  have he : x.valMinAbs.natAbs ≤ 2*2^(m-u-10) := by
    unfold epfLen at hx
    exact_mod_cast hx
  have hh : ((epfQ b u:ℤ)*x.valMinAbs).natAbs ≤ (2:ℕ)^m/2 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    have hh := Nat.mul_le_mul ((epfQ_lt hb u).le.trans (Nat.mul_le_mul_right _ hb')) he
    refine (Nat.mul_le_mul_right 2 hh).trans ?_
    rw [← pow_add,← pow_succ',← pow_add,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he' := epf_len_abs _ hh
  rw [Int.cast_mul,Int.cast_natCast,coe_valMinAbs,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.cast_mul] at he'
  exact he'

lemma epf_alias_low (hb : 2 ≤ b) (hb' : b ≤ 2^7)
    (hu : u ≤ v) (hv : v+10 ≤ m)
    (hx : epfLen x ≤ 2*((↑(2^(m-u-10):ℕ)):ℝ))
    (h : epfLen ((epfQ b u:epfG m)*x) ≤ (2:ℝ)^(m-(v-u)+2*H+10)) :
    epfLen x ≤ 2^(2*H+10)*((↑(2^(m-v):ℕ)):ℝ) := by
  rw [epf_alias_level (by omega) hb hb' hx] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^u by positivity)
  refine ((mul_le_mul_of_nonneg_right (epfQ_ge_real hb u) (epf_len_nonneg _)).trans h).trans ?_
  push_cast
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

lemma epf_angle_band (hu : u+10 ≤ m)
    (hx : epfLen x ≤ 2*((↑(2^(m-u-10):ℕ)):ℝ)) : |epfAngle x| * 2^u ≤ 1 := by
  rw [epf_angle_abs,div_mul_eq_mul_div,div_le_one (by positivity)]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by exact_mod_cast epf_band_level hu)

lemma epfFuture.link {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}
    (hq : epfFuture W v N A')
    (hp : ∀ t, A.vhat t ≠ 0 → ∀ e : epfR × epfR, epfSupport B u v (epfAngle (t (.inl e))) ⊆ W) :
    epfFuture W u N (A.mix A') := by
  intro t ht e i hi
  rw [epLaw.vhat_mix] at ht
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨h,hf⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
  rcases lt_or_ge i v with h|h
  · exact hp t hl e (mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,h⟩,hf⟩)
  · exact hq t hr e (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,h₂⟩,hf⟩)

end EPFAlias

section EPFLocalNet
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

variable {D E : ℝ} {S : Finset ℝ} {R : epLaw (epfVec (epfLiftCoord B) (2^m))}

def epfLocalPack {r : ℕ} (B : Finset ℕ) (c : Fin r → ℕ) (W : Finset ℕ)
    (u v N : ℕ) (D : ℝ) : Prop :=
  ∀ S : Finset ℝ, epfSpan u S → (∀ x ∈ S, epfOrigin B c W u N x) →
    (epfPack S v:ℝ) ≤ Real.exp D

def epfOnly (i : Fin 1) : ℕ := 1

lemma epf_origin_only {x : ℝ} (h : epfSupport B u N x ⊆ W) :
    epfOrigin B epfOnly W u N x := by
  refine ⟨fun _ => x,?_,fun _ => h⟩
  simp [epfMix,epfOnly]

lemma epf_scalar_net (hu : u ≤ v) (hv : v+10 ≤ m)
    (hp : epfLocalPack B epfOnly W u v N D) (hq : epfFuture W u N R)
    (e : epfR × epfR) (H : ℕ) :
    ∃ S : Finset (epfG m), (S.card:ℝ) ≤ Real.exp D ∧
      ∀ t, R.vhat t ≠ 0 → epfCube (2*↑(2^(m-u-10):ℕ)) t →
        ∃ z ∈ S, epfLen (t (.inl e)-z) ≤ 2^(2*H+10)*((↑(2^(m-v):ℕ)):ℝ) := by
  let I := univ.filter (fun t : epfVec (epfLiftCoord B) (2^m) =>
    R.vhat t ≠ 0 ∧ epfCube (2*↑(2^(m-u-10):ℕ)) t)
  let S := I.image (fun t => epfAngle (t (.inl e)))
  have hs : epfSpan u S := by
    apply epf_span_abs
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact epf_angle_band (by omega) ((mem_filter.mp ht).2.2 _)
  have ho : ∀ x ∈ S, epfOrigin B epfOnly W u N x := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact epf_origin_only (hq t (mem_filter.mp ht).2.1 e)
  obtain ⟨P,hP,hsep,he⟩ := epf_pack_max S v
  have hre (x : ℝ) (hx : x ∈ P) : ∃ t : epfG m, epfAngle t = x := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp (hP hx)
    exact ⟨_,rfl⟩
  choose! g hg using hre
  refine ⟨P.image g,(Nat.cast_le.mpr card_image_le).trans ?_,fun t ht hc => ?_⟩
  · rw [he];exact hp S hs ho
  · obtain ⟨x,hx,he'⟩ := epf_pack_cover hP hsep he _ (show epfAngle (t (.inl e)) ∈ S from
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ t,ht,hc⟩))
    rw [← hg _ hx] at he'
    refine ⟨_,mem_image_of_mem _ hx,(epf_angle_sub (by omega) he').trans ?_⟩
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)

lemma epf_mix_net (hb : epfBounded B 7) (hu : u ≤ v) (hv : v+10 ≤ m)
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (hq : epfFuture W u N R)
    (hx : ∀ t, R.vhat t ≠ 0 →
      epLaw.epfWireHat hm (epfShadowMask B L m u v H J Y).p (epfDMask t) ≠ 0) :
    epfVNet R (2^(m-u-10)) (2^(m-v)) (2^(2*H+10)) (Real.exp D) := by
  intro i
  cases i with
  | inl e => exact epf_scalar_net hu hv hp hq e H
  | inr i =>
    refine ⟨{0},by simpa using Real.one_le_exp_iff.mpr hd,fun t ht hc =>
      ⟨0,mem_singleton_self _,?_⟩⟩
    rw [sub_zero]
    exact epf_alias_low (hb _ i.2.2).1 (hb _ i.2.2).2 hu hv (hc _)
      (epf_weave_silent (by omega) (hx t ht) i)

end EPFLocalNet

section EPFQuotaPack
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

variable {D E : ℝ} {S : Finset ℝ} {R : epLaw (epfVec (epfLiftCoord B) (2^m))}

variable {c : epfR → ℕ} {X : ℝ → Prop}

lemma epf_tally_of_finset {Y : Type} [Nonempty Y] {q : ℕ → Y → ℤ} {Z : Y → Prop}
    (h : ∀ S : Finset Y, (∀ x ∈ S, Z x) → ((S.image (q u)).card:ℝ) ≤ Real.exp D) :
    epfTally q Z u D := by
  let T := {z : ℤ | ∃ x, Z x ∧ q u x = z}
  have hh (I : Finset ℤ) (hi : ↑I ⊆ T) : (I.card:ℝ) ≤ Real.exp D := by
    choose! f hf hg using fun i (h : i ∈ I) => (show ∃ x, Z x ∧ q u x = i from hi h)
    have hs : I ⊆ (I.image f).image (q u) :=
      fun x hx => mem_image.mpr ⟨f x,mem_image_of_mem f hx,hg x hx⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans (h _ ?_)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hf _ hi
  have hf : T.Finite := by
    by_contra ht
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp D)
    obtain ⟨I,hI,hcard⟩ := Set.Infinite.exists_subset_card_eq ht n
    exact hn.not_ge (hcard ▸ hh I hI)
  exact ⟨hf.toFinset,hh _ (by simp),fun x hx => hf.mem_toFinset.mpr ⟨x,hx,rfl⟩⟩

lemma epf_tag_near (q : ℕ → ℝ → ℤ)
    (hq : ∀ x y, |x-y| * 2^v ≤ 1 → q v x ∈ Icc (q v y-2) (q v y+2))
    (h : (epfPack S v:ℝ) ≤ Real.exp D) :
    ((S.image (q v)).card:ℝ) ≤ Real.exp (D+5) := by
  obtain ⟨T,ht,hs,he⟩ := epf_pack_max S v
  let g (x) := Icc (q v x-2) (q v x+2)
  have hh : S.image (q v) ⊆ T.biUnion g := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hxy⟩ := epf_pack_cover ht hs he x hx
    exact mem_biUnion.mpr ⟨y,hy,hq x y hxy⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans (epf_union_count (by rw [he];exact h) ?_)
  intro x _
  have hh' : (g x).card = 5 := by unfold g;rw [Int.card_Icc];omega
  rw [hh']
  push_cast
  linarith [Real.add_one_le_exp (5:ℝ)]

lemma epf_cell_near (v : ℕ) {x y : ℝ} (h : |x-y| * 2^v ≤ 1) :
    epfCell v x ∈ Icc (epfCell v y-2) (epfCell v y+2) := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^v),← abs_mul,abs_le,sub_mul] at h
  have hx := epf_cell_mem v x
  have hy := epf_cell_mem v y
  have hh : (epfCell v y:ℝ)-2 ≤ epfCell v x ∧
      (epfCell v x:ℝ) ≤ epfCell v y+2 := by constructor <;> linarith
  exact mem_Icc.mpr (by exact_mod_cast hh)

lemma epf_floor_tag_near (v : ℕ) {x y : ℝ} (h : |x-y| * 2^v ≤ 1) :
    epfFloorTag v x ∈ Icc (epfFloorTag v y-2) (epfFloorTag v y+2) := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^v),← abs_mul,abs_le,sub_mul] at h
  have hx := epf_floor_tag_mem v x
  have hy := epf_floor_tag_mem v y
  have hh : (epfFloorTag v y:ℝ)-2 ≤ epfFloorTag v x ∧
      (epfFloorTag v x:ℝ) ≤ epfFloorTag v y+2 := by constructor <;> linarith
  exact mem_Icc.mpr (by exact_mod_cast hh)

end EPFQuotaPack

section EPFQuotaCost
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

variable {D E : ℝ} {S : Finset ℝ} {R : epLaw (epfVec (epfLiftCoord B) (2^m))}

variable {c : epfR → ℕ} {X : ℝ → Prop}

lemma epfLocalPack.cell (hp : epfLocalPack B epfOnly W u v N D)
    (hx : ∀ x, X x → epfSupport B u N x ⊆ W) :
    epfQuota epfCell X u v (D+5) := by
  intro z
  suffices hh : epfTally epfCell (fun x => X x ∧ epfCell u x = z) v (D+5) by
    obtain ⟨I,hI,hi⟩ := hh
    exact ⟨I,hI,fun x h h' => hi x ⟨h,h'⟩⟩
  apply epf_tally_of_finset
  intro S hs
  apply epf_tag_near _ (fun _ _ => epf_cell_near _)
  apply hp _ _ (fun x h => epf_origin_only (hx _ (hs _ h).1))
  intro x h y h'
  exact (epf_cell_span ((hs x h).2.trans (hs y h').2.symm)).trans (by norm_num)

lemma epfLocalPack.scalar (hp : epfLocalPack B c W u v N D)
    (hx : ∀ x, X x → epfSupport B u N x ⊆ W) :
    epfQuota (epfSTag c) (epfAll X) u v (D+5) := by
  intro z
  suffices hh : epfTally (epfSTag c) (fun x => epfAll X x ∧ epfSTag c u x = z) v (D+5) by
    obtain ⟨I,hI,hi⟩ := hh
    exact ⟨I,hI,fun x h h' => hi x ⟨h,h'⟩⟩
  apply epf_tally_of_finset
  intro S hs
  rw [show S.image (epfSTag c v) = (S.image (epgScalar c)).image (epfFloorTag v) by
    rw [image_image];rfl]
  apply epf_tag_near _ (fun _ _ => epf_floor_tag_near _)
  apply hp
  · intro x h y h'
    obtain ⟨x,h₁,rfl⟩ := mem_image.mp h
    obtain ⟨y,h₂,rfl⟩ := mem_image.mp h'
    exact (epf_floor_tag_span ((hs x h₁).2.trans (hs y h₂).2.symm)).trans (by norm_num)
  · intro x h
    obtain ⟨x,h₁,rfl⟩ := mem_image.mp h
    exact ⟨x,rfl,fun i => hx _ ((hs _ h₁).1 i)⟩

def epfRecordQuota (B : Finset ℕ) (c : epfR → ℕ) (X : ℝ → Prop)
    (u v : ℕ) (D : ℝ) : Prop :=
  ∀ z z' : ℤ, ∃ I : Finset (epfR × B → ℤ), (I.card:ℝ) ≤ Real.exp D ∧
    ∀ x : epfR → ℝ, epfAll X x → epfSTag c u x = z → epfSTag c v x = z' →
      epfRayRecord B u v x ∈ I

lemma epfRecordQuota.select
    (hr : epfRecordQuota B c X u v D) (hs : epfQuota (epfSTag c) (epfAll X) u v E)
    (z : ℤ) :
    ∃ S : Finset (epfR → ℝ), (S.card:ℝ) ≤ Real.exp (E+D) ∧
      ∀ x : epfR → ℝ, epfAll X x → epfSTag c u x = z → ∃ y ∈ S,
        epfSTag c v x = epfSTag c v y ∧ epfRayRecord B u v x = epfRayRecord B u v y := by
  obtain ⟨I,hI,hi⟩ := hs z
  choose Q hq hy using hr z
  let key (x : epfR → ℝ) := (epfSTag c v x,epfRayRecord B u v x)
  let pick (k : ℤ × (epfR × B → ℤ)) := if h : ∃ x, key x = k then h.choose else 0
  have he (x : epfR → ℝ) : key (pick (key x)) = key x := by
    unfold pick
    rw [dif_pos (show ∃ y, key y = key x from ⟨x,rfl⟩)]
    exact Classical.choose_spec (show ∃ y, key y = key x from ⟨x,rfl⟩)
  let Y (i : ℤ) := (Q i).image fun t => pick (i,t)
  refine ⟨I.biUnion Y,epf_union_count hI (fun i _ =>
    (Nat.cast_le.mpr card_image_le).trans (hq _)),fun x hx hz => ?_⟩
  exact ⟨pick (key x),mem_biUnion.mpr ⟨_,hi _ hx hz,mem_image_of_mem _
    (hy _ x hx hz rfl)⟩,Prod.mk.inj (he x).symm⟩

end EPFQuotaCost

section EPFLiftNet
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

variable {D E : ℝ} {S : Finset ℝ} {R : epLaw (epfVec (epfLiftCoord B) (2^m))}

lemma epf_triple_bounded {d : ℕ} {τ : ℝ} (ht : epfTriple B p d τ) :
    epfBounded B 7 := by
  intro b hb
  rw [ht.radices] at hb
  simp only [mem_insert,mem_singleton] at hb
  rcases ht.last with rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide

lemma epf_triple_card {d : ℕ} {τ : ℝ} (ht : epfTriple B p d τ) :
    Fintype.card B = 3 := by
  rw [Fintype.card_coe,ht.radices]
  rcases ht.last with rfl|rfl <;> decide

lemma epf_triple_dim (hB : Fintype.card B = 3) :
    Fintype.card (epfLiftCoord B) = 180 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,hB,Fintype.card_fin]

noncomputable def epfShiftLift (hm : 2^m ∣ L) (hb : epfModel B p)
    (u v H J : ℕ) (f : epfSigned (epfDeck B L)) (Y : epfR → ℝ) :=
  epfLiftLaw hm (f.mix (epfPrimal hb u v L)).p (epfShadowMask B L m u v H J Y).p

lemma epfHush.advance (hf : epfHush hm B u v N H 7 U f) (hb : epfModel B p)
    (hB : epfBounded B 7) (hu : u ≤ v) (hv : v+10 ≤ m)
    (hU : epfGuarded U W u v (epfGuardLen H 7))
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (hR : epfFuture W v N R) (Y : epfR → ℝ) :
    epfFuture W u N ((epfShiftLift hm hb u v H 7 f Y).mix R) ∧
    epfVNet ((epfShiftLift hm hb u v H 7 f Y).mix R)
      (2^(m-u-10)) (2^(m-v)) (2^(2*H+10)) (Real.exp D) := by
  have hh : epfFuture W u N ((epfShiftLift hm hb u v H 7 f Y).mix R) := by
    apply hR.link
    intro t ht e
    unfold epfShiftLift at ht
    obtain ⟨hl,hr⟩ := epf_wire_live ht
    exact epf_lift_quiet hB (by omega) hU (hf.support hb (hl e)) hr
  refine ⟨hh,epf_mix_net (hm:=hm) (Y:=Y) (J:=7) hB hu hv hp hd hh ?_⟩
  intro t ht
  rw [epLaw.vhat_mix] at ht
  exact (epf_wire_live (mul_ne_zero_iff.mp ht).1).2

lemma epf_lift_mass (hm : 2^m ∣ L) (A : epLaw (epfDeck B L)) (C : epLaw (epfTray B L)) :
    (epfLiftLaw hm A C).mass = A.mass^144 * C.mass := by
  rw [epfLiftLaw,epLaw.push_mass,epfBatch,epLaw.mass_prod,epLaw.tuple_mass,
    prod_const,card_univ,Fintype.card_prod,Fintype.card_fin]

noncomputable def epfMaskRate (H : ℕ) := 36*(7*epfGrain H 7)

lemma epfHush.shift_mass (hf : epfHush hm B u v N H 7 U f)
    (hb : epfModel B p) (hB : Fintype.card B = 3) (hv : v ≤ m) (Y : epfR → ℝ) :
    (epfShiftLift hm hb u v H 7 f Y).mass ≤
      Real.exp (144*(epfHushRate B H 7 * (U.card + (1:ℝ)) + Real.log (epfBaseFactor B)) +
        epfMaskRate H) := by
  rw [epfShiftLift,epf_lift_mass,Real.exp_add]
  have hg : (epfShadowMask B L m u v H 7 Y).p.mass ≤ Real.exp (epfMaskRate H) := by
    apply (epf_weave_mass hv).trans_eq
    rw [Fintype.card_prod,hB,Fintype.card_fin]
    norm_num [epfMaskRate]
  refine mul_le_mul ?_ hg (epLaw.mass_nn _) (Real.exp_pos _).le
  exact (pow_le_pow_left₀ (epLaw.mass_nn _) (hf.rate hb) 144).trans_eq
    (by rw [← Real.exp_nat_mul];norm_num)

end EPFLiftNet

section EPFLiftCarry
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

variable {D E : ℝ} {S : Finset ℝ} {R : epLaw (epfVec (epfLiftCoord B) (2^m))}

noncomputable def epfSparseFixed (B : Finset ℕ) (H : ℕ) :=
  180*Real.log (4194304*((2:ℝ)^(2*H+10)+2)) +
    144*Real.log (epfBaseFactor B) + epfMaskRate H + 144*epfHushRate B H 7

noncomputable def epfSparseCap (B : Finset ℕ) (H : ℕ) (U : Finset ℕ) (D : ℝ) :=
  epfSparseFixed B H + 180*D + 144*epfHushRate B H 7*U.card

lemma epf_sparse_exp (B : Finset ℕ) (H : ℕ) (U : Finset ℕ) (D : ℝ) (u v : ℕ) :
    (4194304*Real.exp D*((2:ℝ)^(2*H+10)+2)/(2:ℝ)^(v-u))^180 *
      Real.exp (144*(epfHushRate B H 7 * (U.card + (1:ℝ)) + Real.log (epfBaseFactor B)) +
        epfMaskRate H) =
      Real.exp (epfSparseCap B H U D-180*epgWidth u v) := by
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp,Real.log_exp,
    mul_right_comm (4194304:ℝ),Real.log_mul (by positivity) (by positivity),Real.log_exp]
  unfold epfSparseCap epfSparseFixed epgWidth
  push_cast
  ring

lemma epfHush.carry (hf : epfHush hm B u v N H 7 U f) (hb : epfModel B p)
    (hB : epfBounded B 7) (hB' : Fintype.card B = 3) (hu : u ≤ v) (hv : v+10 ≤ m)
    (hU : epfGuarded U W u v (epfGuardLen H 7))
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (Y : epfR → ℝ) : epfCarry W u v N (epfShiftLift hm hb u v H 7 f Y)
      (epfSparseCap B H U D) := by
  intro q hq
  obtain ⟨hl,hr⟩ := hf.advance hb hB hu hv hU hp hd hq Y
  refine ⟨hl,fun E he => ?_⟩
  apply (hr.mix (one_le_pow₀ one_le_two) he hu hv).mono
  rw [epf_triple_dim hB',← epf_sparse_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.shift_mass hb hB' (by omega) Y) (by positivity))
    (epf_box_nn he)

lemma epfHush.issue (hf : epfHush hm B u v N H 7 U f) (hb : epfModel B p)
    (hB : epfBounded B 7) (hB' : Fintype.card B = 3) (hu : u ≤ v) (hv : v+10 ≤ m)
    (hv' : v ≤ N) (hh : 9 ≤ H)
    (hU : epfGuarded U W u v (epfGuardLen H 7))
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (Y : epfR → ℝ) : epfIssue hm W u v N (f.mix (epfPrimal hb u v L))
      (epfShadowMask B L m u v H 7 Y) (epfSparseCap B H U D) := by
  obtain ⟨hl,hm',_⟩ := epf_shadow_mask hm hB hu hv' (by omega) hh Y
  exact ⟨hl,hm',hf.carry hb hB hB' hu hv hU hp hd Y⟩

end EPFLiftCarry

section EPFSparsePatch
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L b H J d : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {x y t : epfG m}

variable {T : epfVec (epfLiftCoord B) (2^m)}
    {A : epLaw (epfDeck B L)} {C : epLaw (epfTray B L)}

variable {U W : Finset ℕ} {f : epfSigned (epfDeck B L)}
    {Y : epfR → ℝ} {e : epfR × epfR}

variable {D E : ℝ} {S : Finset ℝ} {R : epLaw (epfVec (epfLiftCoord B) (2^m))}

variable {c : epfR → ℕ} {X : ℝ → Prop} {P : epfG m → Prop} {G : ℝ}

lemma epfHush.offer (hf : epfHush hm B u v N H 7 U f) (hb : epfModel B p)
    (hB : epfBounded B 7) (hB' : Fintype.card B = 3) (hu : u ≤ v) (hv : v+10 ≤ m)
    (hv' : v ≤ N) (hh : 9 ≤ H)
    (hU : epfGuarded U W u v (epfGuardLen H 7))
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (hr : epfRecordQuota B c X u v G) (hs : epfQuota (epfSTag c) (epfAll X) u v E) :
    epfOffer hm W c X u v N (f.mix (epfPrimal hb u v L)) (E+G)
      (epfSparseCap B H U D) := by
  intro z
  obtain ⟨S,hS,hx⟩ := hr.select hs z
  let mask (x) := (epfSTag c v x,epfShadowMask B L m u v H 7 x)
  refine ⟨S.image mask,(Nat.cast_le.mpr card_image_le).trans hS,?_,?_⟩
  · intro j hj
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact hf.issue hb hB hB' hu hv hv' hh hU hp hd y
  · intro x hx' hz
    obtain ⟨y,hy,he,hr'⟩ := hx x hx' hz
    exact ⟨mask y,mem_image_of_mem mask hy,he,
      (epf_shadow_mask hm hB hu hv' (by omega) hh y).2.2 x hr'⟩

lemma epf_sparse_patch (hb : epfModel B p)
    (hB : epfBounded B 7) (hB' : Fintype.card B = 3) (hu : u ≤ v) (hv : v+10 ≤ m)
    (hv' : v ≤ N) (hh : 9 ≤ H) (hu' : U ⊆ Ico u v)
    (hU : epfGuarded U W u v (epfGuardLen H 7))
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (hq : epfLocalPack B c W u v N E) (hr : epfRecordQuota B c X u v G)
    (hx : ∀ x, X x → epfSupport B u N x ⊆ W)
    (hP : ∀ t, P t → epfSupport B u v (epfAngle t) ⊆ U) :
    epfJointPatch hm B p W c X P u v N
      (D+5) (E+5) (E+5+G+epfSparseCap B H U D) := by
  obtain ⟨f,hf⟩ := epf_hush_exists (hm:=hm) hB hu hv' (by omega) (by omega : 7 ≤ H) hu'
  have he := hf.channel hb hu hv'
  exact ⟨hp.cell hx,hq.scalar hx,_,_,_,le_rfl,
    ⟨he.1,he.2.1,fun t h => he.2.2 _ (hP _ h)⟩,
    hf.offer hb hB hB' hu hv hv' hh hU hp hd hr (hq.scalar hx)⟩

end EPFSparsePatch
section EPFThick
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfThickChunk (i : ℕ × ℕ) := Ico i.1 (i.1+i.2)
def epfThickChunkHull (i : ℕ × ℕ) := Ico (i.1-i.2) (i.1+2*i.2)

noncomputable def epfThickTests (U : Finset ℕ) (u v J : ℕ) (γ : ℝ) :=
  ((Ico u v ×ˢ range (v+1))).filter fun i => J ≤ i.2 ∧ i.1+i.2 ≤ v ∧
    γ*i.2 < epfCount U i.1 (i.1+i.2)

noncomputable def epfThick (U : Finset ℕ) (u v J : ℕ) (γ : ℝ) :=
  (epfThickTests U u v J γ).biUnion epfThickChunk

noncomputable def epfThickTier (U : Finset ℕ) (u v J : ℕ) (γ : ℝ) :=
  U ∩ epfThick U u v J γ

lemma epf_thick_mem :
    i ∈ epfThick U u v J γ ↔
      ∃ s r : ℕ, u ≤ s ∧ J ≤ r ∧ s+r ≤ v ∧ γ*r < epfCount U s (s+r) ∧ s ≤ i ∧ i < s+r := by
  constructor
  · intro h
    obtain ⟨⟨s,r⟩,hh,hi⟩ := mem_biUnion.mp h
    obtain ⟨hr,h₀,h₁,h₂⟩ := mem_filter.mp hh
    exact ⟨s,r,(mem_Ico.mp (mem_product.mp hr).1).1,h₀,h₁,h₂,mem_Ico.mp hi⟩
  · rintro ⟨s,r,hu,hj,hv,hγ,h₀,h₁⟩
    exact mem_biUnion.mpr ⟨(s,r),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hu,by omega⟩,mem_range.mpr (by omega)⟩,
        hj,hv,hγ⟩,mem_Ico.mpr ⟨h₀,h₁⟩⟩

lemma epf_thick_sub : epfThick U u v J γ ⊆ Ico u v := by
  intro i hi
  obtain ⟨s,r,hu,_,hv,_,hl,hr⟩ := epf_thick_mem.mp hi
  exact mem_Ico.mpr ⟨hu.trans hl,hr.trans_le hv⟩

lemma epf_thick_long (hi : i ∈ epfThick U u v J γ) :
    ∃ s r : ℕ, J ≤ r ∧ s ≤ i ∧ i < s+r ∧ Ico s (s+r) ⊆ epfThick U u v J γ := by
  obtain ⟨s,r,hu,hj,hv,hγ,hl,hr⟩ := epf_thick_mem.mp hi
  exact ⟨s,r,hj,hl,hr,fun k hk =>
    epf_thick_mem.mpr ⟨s,r,hu,hj,hv,hγ,mem_Ico.mp hk⟩⟩

lemma epf_thick_tier_mono (hj : J ≤ H) : epfThickTier U u v H γ ⊆ epfThickTier U u v J γ := by
  intro i hi
  obtain ⟨hu,hi⟩ := mem_inter.mp hi
  obtain ⟨s,r,h₀,hr,h₁,h₂,h₃⟩ := epf_thick_mem.mp hi
  exact mem_inter.mpr ⟨hu,epf_thick_mem.mpr ⟨s,r,h₀,hj.trans hr,h₁,h₂,h₃⟩⟩

lemma epf_thick_chunk_hull {x y : ℕ × ℕ} (h : ¬Disjoint (epfThickChunk x) (epfThickChunk y))
    (h' : x.2 ≤ y.2) : epfThickChunk x ⊆ epfThickChunkHull y := by
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hj
  intro k hk
  obtain ⟨h₅,h₆⟩ := mem_Ico.mp hk
  exact mem_Ico.mpr ⟨by omega,by omega⟩

lemma epf_thick_chunk_size (x : ℕ × ℕ) : (epfThickChunkHull x).card ≤ 3*x.2 := by
  rw [epfThickChunkHull,Nat.card_Ico]
  omega

end EPFThick

section EPFWidth
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

lemma epf_thick_aux (hγ : 0 ≤ γ) (hJ : 0 < J)
    (F : Finset (ℕ × ℕ)) (h : F ⊆ epfThickTests U u v J γ) :
    γ*(F.biUnion epfThickChunk).card ≤ 3*((U ∩ F.biUnion epfThickChunk).card : ℝ) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with hf|hf
    · simp [hf]
    obtain ⟨x,hx,hmax⟩ := F.exists_max_image Prod.snd hf
    obtain ⟨_,hJ',_,hd⟩ := mem_filter.mp (h hx)
    let G := F.filter fun y => Disjoint (epfThickChunk y) (epfThickChunk x)
    have hG : G ⊆ F := filter_subset _ _
    have hs : G ⊂ F := by
      refine ⟨hG,fun he => ?_⟩
      have hh := (mem_filter.mp (he hx)).2
      have h₀ : x.1 ∈ epfThickChunk x := mem_Ico.mpr ⟨le_rfl,by omega⟩
      exact disjoint_left.mp hh h₀ h₀
    have hu : F.biUnion epfThickChunk ⊆ G.biUnion epfThickChunk ∪ epfThickChunkHull x := by
      intro i hi
      obtain ⟨y,hy,hi⟩ := mem_biUnion.mp hi
      by_cases hg : Disjoint (epfThickChunk y) (epfThickChunk x)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,hg⟩,hi⟩)
      · exact mem_union_right _ (epf_thick_chunk_hull hg (hmax y hy) hi)
    have hl : (F.biUnion epfThickChunk).card ≤
        (G.biUnion epfThickChunk).card + 3*x.2 :=
      (card_le_card hu).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (epf_thick_chunk_size x) _))
    let S := epfSlice U x.1 (x.1+x.2)
    let T := U ∩ G.biUnion epfThickChunk
    have hdj : Disjoint T S := by
      refine disjoint_left.mpr ?_
      intro i ht hs
      obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp (mem_inter.mp ht).2
      exact disjoint_left.mp (mem_filter.mp hy).2 hy' (mem_filter.mp hs).1
    have hh : T ∪ S ⊆ U ∩ F.biUnion epfThickChunk := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨hu,hh⟩ := mem_inter.mp hi
        obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hh
        exact mem_inter.mpr ⟨hu,mem_biUnion.mpr ⟨y,hG hy,hy'⟩⟩
      · exact mem_inter.mpr ⟨(mem_filter.mp hi).2,
          mem_biUnion.mpr ⟨x,hx,(mem_filter.mp hi).1⟩⟩
    have hr := card_le_card hh
    rw [card_union_of_disjoint hdj] at hr
    have hrr : (T.card : ℝ)+S.card ≤ (U ∩ F.biUnion epfThickChunk).card := by exact_mod_cast hr
    have hll : ((F.biUnion epfThickChunk).card : ℝ) ≤
        (G.biUnion epfThickChunk).card + 3*(x.2 : ℝ) := by exact_mod_cast hl
    have hi : γ*(G.biUnion epfThickChunk).card ≤ 3*(T.card : ℝ) := ih G hs (hG.trans h)
    change γ*(x.2 : ℝ) < S.card at hd
    linarith [mul_le_mul_of_nonneg_left hll hγ]

lemma epf_thick_bound (hγ : 0 ≤ γ) (hJ : 0 < J) (U : Finset ℕ) (u v : ℕ) :
    γ*(epfThick U u v J γ).card ≤ 3*(U.card:ℝ) := by
  exact (epf_thick_aux hγ hJ _ Subset.rfl).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_left))
      (by norm_num))

end EPFWidth

section EPFRun
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfThinRun (S : Finset ℕ) (u v N : ℕ) :=
  Disjoint (Ico u v) S ∧ (v = N ∨ v ∈ S)

def epfRun (S : Finset ℕ) (u v N : ℕ) :=
  Ico u v ⊆ S ∨ epfThinRun S u v N

structure epfRuns (S : Finset ℕ) (a N n : ℕ) (w : ℕ → ℕ) : Prop where
  start : w 0 = a
  finish : w n = N
  mono : Monotone w
  windows : ∀ i < n, epfRun S (w i) (w (i+1)) N

lemma epf_runs_next (S : Finset ℕ) (hu : a < N) :
    ∃ b, a < b ∧ b ≤ N ∧ (b = N ∨ (b ∈ S ↔ a ∉ S)) ∧
      ∀ i ∈ Ico a b, i ∈ S ↔ a ∈ S := by
  let P (b : ℕ) := a < b ∧ (b = N ∨ (b ∈ S ↔ a ∉ S))
  have he : ∃ b, P b := ⟨N,hu,Or.inl rfl⟩
  have hh : P (Nat.find he) := Nat.find_spec he
  refine ⟨Nat.find he,hh.1,Nat.find_min' he ⟨hu,Or.inl rfl⟩,hh.2,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  rcases ha.eq_or_lt with rfl|ha
  · simp
  by_contra h
  apply Nat.find_min he hb
  exact ⟨ha,Or.inr (by tauto)⟩

lemma epf_runs_step (hS : S ⊆ Ico u N)
    (hl : ∀ i ∈ S, ∃ s r : ℕ, J ≤ r ∧ s ≤ i ∧ i < s+r ∧ Ico s (s+r) ⊆ S)
    (ha : a ≤ N) (he : a ∈ S → ∀ i, i+1 = a → i ∉ S) :
    ∃ n w, epfRuns S a N n w ∧
      n*J ≤ 2*(epfSlice S a N).card + if a ∈ S ∨ a = N then 0 else J := by
  induction hd : N-a using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    rcases ha.eq_or_lt with rfl|ha
    · exact ⟨0,fun _ => a,⟨rfl,rfl,monotone_const,fun _ h => by omega⟩,by simp⟩
    obtain ⟨b,hb,hb',hs,hc⟩ := epf_runs_next S ha
    have h₁ : b ∈ S → ∀ i, i+1 = b → i ∉ S := by
      intro h i hi hi'
      have ha' := (hc i (mem_Ico.mpr ⟨by omega,by omega⟩)).mp hi'
      rcases hs with hh|hh
      · exact (mem_Ico.mp (hS h)).2.ne hh
      · exact (hh.mp h) ha'
    obtain ⟨n,w,hw,hnum⟩ := ih (N-b) (by omega) hb' h₁ rfl
    have hrun : epfRun S a b N := by
      by_cases h : a ∈ S
      · exact Or.inl (fun i hi => (hc i hi).mpr h)
      · exact Or.inr ⟨disjoint_left.mpr (fun i hi h' => h ((hc i hi).mp h')),
          hs.imp_right (fun hs => hs.mpr h)⟩
    let y : ℕ → ℕ
      | 0 => a
      | i+1 => w i
    refine ⟨n+1,y,⟨rfl,hw.finish,monotone_nat_of_le_succ ?_,?_⟩,?_⟩
    · rintro (_|i)
      · change a ≤ w 0
        rw [hw.start]
        exact hb.le
      · exact hw.mono (Nat.le_succ i)
    · rintro (_|i) hi
      · change epfRun S a (w 0) N
        rw [hw.start]
        exact hrun
      · exact hw.windows i (by omega)
    have hcard : (epfSlice S a b).card + (epfSlice S b N).card =
        (epfSlice S a N).card := by
      have hh := epf_count_add S hb.le hb'
      unfold epfCount at hh
      exact_mod_cast hh
    rw [Nat.add_mul,one_mul]
    by_cases h : a ∈ S
    · obtain ⟨s,r,hj,hl,hr,hf⟩ := hl a h
      have hsa : s = a := by
        by_contra hn
        exact he h (a-1) (by omega) (hf (mem_Ico.mpr ⟨by omega,by omega⟩))
      have hsb : s+r ≤ b := by
        by_contra! hlt
        have hbs : b ∈ S := hf (mem_Ico.mpr ⟨by omega,hlt⟩)
        rcases hs with hh|hh
        · exact (mem_Ico.mp (hS hbs)).2.ne hh
        · exact (hh.mp hbs) h
      have hsub : Ico s (s+r) ⊆ epfSlice S a b := by
        intro i hi
        obtain ⟨h₀,h₁⟩ := mem_Ico.mp hi
        exact epf_slice_mem.mpr ⟨by omega,by omega,hf hi⟩
      have hsize := card_le_card hsub
      rw [Nat.card_Ico] at hsize
      rw [if_pos (Or.inl h)]
      split_ifs at hnum <;> omega
    · rw [if_neg (not_or.mpr ⟨h,ha.ne⟩)]
      rcases hs with h'|h'
      · rw [if_pos (Or.inr h')] at hnum
        omega
      · rw [if_pos (Or.inl (h'.mpr h))] at hnum
        omega

end EPFRun

section EPFRunWindows
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

lemma epf_thick_runs (ha : a ≤ N) (U : Finset ℕ) (H : ℕ) (γ : ℝ) :
    ∃ n w, epfRuns (epfThick U a N H γ) a N n w ∧
      (n:ℝ)*H ≤ 2*((epfThick U a N H γ).card:ℝ)+H := by
  let S := epfThick U a N H γ
  have he : a ∈ S → ∀ i, i+1 = a → i ∉ S := by
    intro _ i hi hu
    have hh := (mem_Ico.mp (epf_thick_sub hu)).1
    omega
  obtain ⟨n,w,hw,hnum⟩ := epf_runs_step (S:=S) (J:=H) epf_thick_sub
    (fun _ hi => epf_thick_long hi) ha he
  refine ⟨n,w,hw,?_⟩
  have hcard : (epfSlice S a N).card ≤ S.card := card_le_card (fun i hi =>
    (epf_slice_mem.mp hi).2.2)
  have hh : n*H ≤ 2*S.card+H := by split_ifs at hnum <;> omega
  exact_mod_cast hh

variable {t : ℕ → ℕ} {I : Finset ℕ}

lemma epfRuns.of_sub (hr : epfRuns S a N n t) (hI : I ⊆ range n) :
    epfWindows I t (fun i => t (i+1)) a N where
  range i hi := by
    have hh := mem_range.mp (hI hi)
    exact ⟨hr.start ▸ hr.mono (Nat.zero_le i),hr.mono (Nat.le_succ i),
      (hr.mono (Nat.succ_le_of_lt hh)).trans hr.finish.le⟩
  apart i _ j _ hn := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact Or.inl (hr.mono h)
    · exact Or.inr (hr.mono h)

lemma epfRuns.dense_width (hr : epfRuns S a N n t) (hI : I ⊆ range n)
    (hS : ∀ i ∈ I, Ico (t i) (t (i+1)) ⊆ S) :
    ∑ i ∈ I, epgWidth (t i) (t (i+1)) ≤ S.card := by
  have hw := hr.of_sub hI
  refine le_trans (b:=∑ i ∈ I, epfCount S (t i) (t (i+1))) ?_ (hw.charge S)
  apply sum_le_sum
  intro i hi
  have he : epfSlice S (t i) (t (i+1)) = Ico (t i) (t (i+1)) :=
    filter_true_of_mem (fun j hj => hS i hi hj)
  unfold epfCount epgWidth
  rw [he,Nat.card_Ico]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

end EPFRunWindows

section EPFMargin
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfPreZone (R : ℕ) (T : Finset ℕ) := T.biUnion fun i => Icc (i-R) i
def epfWideZone (R N : ℕ) (U S : Finset ℕ) := epfPreZone R (insert N (U ∪ S))

lemma epf_pre_zone : i ∈ epfPreZone R S ↔ ∃ j ∈ S, i ≤ j ∧ j ≤ i+R := by
  constructor
  · intro h
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hij
    exact ⟨j,hj,hu,by omega⟩
  · rintro ⟨j,hj,hl,hu⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_Icc.mpr ⟨by omega,hl⟩⟩

lemma epf_zone_sub : U ∪ S ⊆ epfWideZone R N U S := fun i hi =>
  epf_pre_zone.mpr ⟨i,mem_insert_of_mem hi,le_rfl,by omega⟩

lemma epf_pre_card (R : ℕ) (S : Finset ℕ) :
    ((epfPreZone R S).card:ℝ) ≤ (R+1:ℝ)*S.card := by
  have hh : (epfPreZone R S).card ≤ ∑ _ ∈ S, (R+1) := by
    refine le_trans (card_biUnion_le) (sum_le_sum ?_)
    intro i hi
    rw [Nat.card_Icc]
    omega
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  exact_mod_cast hh

lemma epf_zone_card (R N : ℕ) (U S : Finset ℕ) :
    ((epfWideZone R N U S).card:ℝ) ≤ (R+1:ℝ)*(U.card+S.card+1:ℝ) := by
  refine (epf_pre_card R _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast (card_insert_le N (U ∪ S)).trans (Nat.add_le_add_right (card_union_le _ _) 1)

lemma epfThinRun.guarded (hs : epfThinRun S u v N) (U : Finset ℕ) (R : ℕ) :
    epfGuarded (epfSlice U u v) (epfWideZone R N U S) u v R := by
  intro i hi hi' h
  constructor
  · by_contra! hlt
    apply h
    refine epf_pre_zone.mpr ⟨v,?_,hi'.le,hlt.le⟩
    rcases hs.2 with hv|hv
    · exact mem_insert.mpr (Or.inl hv)
    · exact mem_insert_of_mem (mem_union_right _ hv)
  · intro j hj hj' hu
    exact h (epf_pre_zone.mpr ⟨j,mem_insert_of_mem (mem_union_left _
      (epf_slice_mem.mp hu).2.2),hj,hj'.le⟩)

lemma epfThinRun.trim (hs : epfThinRun S u v N) (U V : Finset ℕ) (R : ℕ)
    (ht : u ≤ i) (ht' : j ≤ v) (hv : v ≤ N) :
    epfCount (epfWideZone R N U S) i j ≤ (R+1:ℝ)*epfCount (U \ V) i j +
      epfCount (epfPreZone R V) i j + R := by
  let W := epfWideZone R N U S
  let X := epfPreZone R (epfSlice (U \ V) i j)
  let Y := epfSlice (epfPreZone R V) i j
  have hsub : epfSlice W i j ⊆ X ∪ Y ∪ Ico (j-R) j := by
    intro x hx
    obtain ⟨hl,hr,hx⟩ := epf_slice_mem.mp hx
    by_cases h : j ≤ x+R
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hr⟩)
    obtain ⟨y,hy,hy',hy''⟩ := epf_pre_zone.mp hx
    have hu : y ∈ U := by
      rcases mem_insert.mp hy with hn|hn
      · omega
      rcases mem_union.mp hn with h₁|h₁
      · exact h₁
      · exact False.elim (disjoint_left.mp hs.1 (mem_Ico.mpr ⟨by omega,by omega⟩) h₁)
    apply mem_union_left
    by_cases h' : y ∈ V
    · exact mem_union_right _ (epf_slice_mem.mpr ⟨hl,hr,epf_pre_zone.mpr ⟨y,h',hy',hy''⟩⟩)
    exact mem_union_left _ (epf_pre_zone.mpr ⟨y,epf_slice_mem.mpr
      ⟨by omega,by omega,mem_sdiff.mpr ⟨hu,h'⟩⟩,hy',hy''⟩)
  have hc : (epfSlice W i j).card ≤ X.card+Y.card+R := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) ?_))
    rw [Nat.card_Ico]
    omega
  have hcr : epfCount W i j ≤ (X.card:ℝ)+Y.card+R := by unfold epfCount; exact_mod_cast hc
  exact hcr.trans (add_le_add_left (add_le_add_left (epf_pre_card R _) _) _)

end EPFMargin

section EPFModerate
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

noncomputable def epfExcess (U : Finset ℕ) (a N J H : ℕ) (γ : ℝ) :=
  epfThickTier U a N J γ \ epfThickTier U a N H γ

lemma epf_excess_card (hj : J ≤ H) (U : Finset ℕ) (a N : ℕ) (γ : ℝ) :
    ((epfExcess U a N J H γ).card : ℝ) =
      (epfThickTier U a N J γ).card - ((epfThickTier U a N H γ).card : ℝ) := by
  have hh : epfThickTier U a N H γ ⊆ epfThickTier U a N J γ := epf_thick_tier_mono hj
  rw [epfExcess,card_sdiff_of_subset hh,Nat.cast_sub (card_le_card hh)]

lemma epfThinRun.low (hs : epfThinRun (epfThick U a N H γ) u v N)
    (hu : a ≤ u) (hv : v ≤ N) (hγ : 0 ≤ γ)
    (ht : u ≤ i) (hn : J ≤ n) (ht' : i+n ≤ v) :
    epfCount (U \ epfExcess U a N J H γ) i (i+n) ≤ γ*n := by
  by_cases hh : epfCount U i (i+n) ≤ γ*n
  · exact (epf_count_mono sdiff_subset _ _).trans hh
  have he : epfSlice (U \ epfExcess U a N J H γ) i (i+n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    obtain ⟨hl,hr,hx⟩ := epf_slice_mem.mp hx
    obtain ⟨hU,hV⟩ := mem_sdiff.mp hx
    apply hV
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hU,epf_thick_mem.mpr
      ⟨i,n,hu.trans ht,hn,ht'.trans hv,not_le.mp hh,hl,hr⟩⟩,?_⟩
    exact fun h => disjoint_left.mp hs.1
      (mem_Ico.mpr ⟨ht.trans hl,hr.trans_le ht'⟩) (mem_inter.mp h).2
  rw [epfCount,he,card_empty,Nat.cast_zero]
  positivity

lemma epfThinRun.original (hs : epfThinRun (epfThick U a N H γ) u v N)
    (hu : a ≤ u) (hv : v ≤ N) (hγ : 0 ≤ γ) (hδ : γ ≤ δ) (J : ℕ) :
    epfOrdinary U (epfExcess U a N J H γ) u v J δ := by
  intro t ht n hn ht'
  let V := epfExcess U a N J H γ
  have hh : epfSlice U t (t+n) ⊆ epfSlice (U \ V) t (t+n) ∪ epfSlice V t (t+n) := by
    intro x hx
    obtain ⟨hl,hr,hx⟩ := epf_slice_mem.mp hx
    by_cases h : x ∈ V
    · exact mem_union_right _ (epf_slice_mem.mpr ⟨hl,hr,h⟩)
    exact mem_union_left _ (epf_slice_mem.mpr ⟨hl,hr,mem_sdiff.mpr ⟨hx,h⟩⟩)
  have hc : epfCount U t (t+n) ≤ epfCount (U \ V) t (t+n) + epfCount V t (t+n) := by
    unfold epfCount
    exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
  exact hc.trans (add_le_add_left ((hs.low hu hv hγ ht hn ht').trans
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))) _)

lemma epfThinRun.widen (hs : epfThinRun (epfThick U a N H γ) u v N)
    (hu : a ≤ u) (hv : v ≤ N) (hγ : 0 ≤ γ) (hδ : (R+1:ℝ)*γ ≤ δ/2) (hd : 0 ≤ δ)
    (hJ : J ≤ k) (hk : (R:ℝ) ≤ δ/2*k) :
    epfOrdinary (epfWideZone R N U (epfThick U a N H γ))
      (epfPreZone R (epfExcess U a N J H γ)) u v k δ := by
  intro t ht n hn ht'
  refine (hs.trim U (epfExcess U a N J H γ) R ht ht' hv).trans ?_
  have h₁ := hs.low hu hv hγ ht (hJ.trans hn) ht'
  have h₂ : (R:ℝ) ≤ δ/2*n :=
    hk.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (R+1:ℝ)),
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)]

end EPFModerate

section EPFPackBudget
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

variable {r : ℕ} {f : Fin r → ℕ}

lemma epf_raw_absolute {T : Finset ℝ} (ht : epfSpan u T) (hu : u ≤ v) :
    epfPack T v ≤ ⌈Real.exp (11*((v-u:ℕ):ℝ)+12)⌉₊ := by
  rcases T.eq_empty_or_nonempty with h|h
  · obtain ⟨S,hs,_,he⟩ := epf_pack_max T v
    rw [h] at hs
    rw [← he,subset_empty.mp hs]
    simp
  have hh := (epf_raw_gauge ht h v).steps (t:=u) (n:=v-u) le_rfl (by omega)
  rw [Nat.add_sub_of_le hu] at hh
  have hi : Real.log (1+(epfPack T v:ℝ)) ≤ 11*((v-u:ℕ):ℝ)+12 := by
    linarith [epf_raw_cost ht h v]
  have hr := Real.exp_le_exp.mpr hi
  rw [Real.exp_log (by positivity)] at hr
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact le_trans (by linarith : (epfPack T v:ℝ) ≤ Real.exp (11*((v-u:ℕ):ℝ)+12))
    (Nat.le_ceil _)

lemma epf_local_best (B : Finset ℕ) (f : Fin r → ℕ) (W : Finset ℕ) (N : ℕ) (hu : u ≤ v) :
    ∃ T : Finset ℝ, epfSpan u T ∧ (∀ x ∈ T, epfOrigin B f W u N x) ∧
      epfLocalPack B f W u v N (Real.log (1+(epfPack T v:ℝ))) := by
  let A : Set ℕ := {n | ∃ T : Finset ℝ, epfSpan u T ∧
    (∀ x ∈ T, epfOrigin B f W u N x) ∧ epfPack T v = n}
  have hh : BddAbove A := by
    refine ⟨⌈Real.exp (11*((v-u:ℕ):ℝ)+12)⌉₊,?_⟩
    rintro n ⟨T,ht,_,rfl⟩
    exact epf_raw_absolute ht hu
  have hn : A.Nonempty := ⟨_,∅,by simp [epfSpan],by simp,rfl⟩
  obtain ⟨n,⟨T,ht,hx,rfl⟩,hmax⟩ := hh.exists_isGreatest_of_nonempty hn
  refine ⟨T,ht,hx,?_⟩
  intro S hs hs'
  rw [Real.exp_log (by positivity)]
  have he : epfPack S v ≤ epfPack T v := hmax ⟨S,hs,hs',rfl⟩
  exact (Nat.cast_le.mpr he).trans (by linarith)

def epfPackPlan {r : ℕ} (B : Finset ℕ) (f : Fin r → ℕ) (k : ℕ)
    (γ ε D C : ℝ) : Prop :=
  ∀ {I : Finset ℕ} {t : ℕ → ℕ} {W V : Finset ℕ} {a N : ℕ},
    epfWindows I t (fun i => t (i+1)) a N →
    (∀ i ∈ I, epfOrdinary W V (t i) (t (i+1)) k γ) →
    ∃ P : ℕ → ℝ, (∀ i ∈ I, 0 ≤ P i ∧ epfLocalPack B f W (t i) (t (i+1)) N (P i)) ∧
      ∑ i ∈ I, P i ≤ ε*W.card + D*V.card + C*(epfLL (N-a)+I.card)

lemma epfClockLaw.plan (hc : epfClockLaw B r γ D) (f : Fin r → ℕ)
    (k : ℕ) (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ epfPackPlan B f k γ ε D C := by
  obtain ⟨C,hC,hp⟩ := hc f k ε he
  refine ⟨C,hC,?_⟩
  intro I t W V a N hw ho
  have hs (i : ℕ) (hi : i ∈ I) := epf_local_best B f W N (hw.range i hi).2.1
  choose! T hT hx hQ using hs
  refine ⟨fun i => Real.log (1+(epfPack (T i) (t (i+1)):ℝ)),?_,hp hw ho hT hx⟩
  exact fun i hi => ⟨Real.log_nonneg (by simp),hQ i hi⟩

end EPFPackBudget

section EPFBraid
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfBraid (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (τ α h : ℝ) (W : Finset ℕ) (c : epfR → ℕ) (X : ℝ → Prop)
    (u v N : ℕ) (E : ℝ) : Prop :=
  ∃ (I : Finset ℕ) (R : ℕ → ℝ → Prop), (I.card:ℝ) ≤ Real.exp E ∧
    (∀ x, X x → ∃ j ∈ I, R j x) ∧
    ∀ j ∈ I, epfClosed hm B p τ α h W c (R j) (fun t => X (epfAngle t)) u v N E

variable {X' : ℝ → Prop} {t : ℕ → ℕ} {e : ℕ → ℝ}

lemma epfBraid.solo (hq : epfClosed hm B p τ α h W c X'
    (fun t => X' (epfAngle t)) u v N E) (he : 0 ≤ E) :
    epfBraid hm B p τ α h W c X' u v N E := by
  refine ⟨{0},fun _ => X',?_,fun _ hx => ⟨0,mem_singleton_self _,hx⟩,fun _ _ => hq⟩
  simpa only [card_singleton,Nat.cast_one] using Real.one_le_exp_iff.mpr he

lemma epfBraid.join (hb : epfModel B p)
    (hx : epfBraid hm B p τ α h W c X' u v N D)
    (hy : epfBraid hm B p τ α h W c X' v w N E) (hu : u ≤ v) (hv : v ≤ w) :
    epfBraid hm B p τ α h W c X' u w N (D+E) := by
  obtain ⟨I,Q,hI,hQ,hx⟩ := hx
  obtain ⟨I',Q',hI',hQ',hy⟩ := hy
  let code (r : ℕ × ℕ) := Nat.pair r.1 r.2
  let R (k : ℕ) (x : ℝ) := Q k.unpair.1 x ∧ Q' k.unpair.2 x
  have he (i j : ℕ) (x : ℝ) : R (code (i,j)) x ↔ Q i x ∧ Q' j x := by
    simp [R,code]
  refine ⟨(I ×ˢ I').image code,R,?_,?_,?_⟩
  · rw [Real.exp_add]
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hI hI' (Nat.cast_nonneg _) (Real.exp_pos _).le
  · intro x hx'
    obtain ⟨i,hi,hu⟩ := hQ x hx'
    obtain ⟨j,hj,hv⟩ := hQ' x hx'
    exact ⟨code (i,j),mem_image_of_mem _ (mem_product.mpr ⟨hi,hj⟩),
      (he _ _ _).mpr ⟨hu,hv⟩⟩
  · intro k hk
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hk
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    apply epfClosed.join hb _ _ hu hv
    · exact (hx i hi).mono (fun x h => ((he _ _ _).mp h).1) (fun _ h => h) le_rfl
    · exact (hy j hj).mono (fun x h => ((he _ _ _).mp h).2) (fun _ h => h) le_rfl

lemma epfBraid.chain (hb : epfModel B p)
    (ht : Monotone t)
    (hx : ∀ i < n, epfBraid hm B p τ α h W c X' (t i) (t (i+1)) N (e i)) :
    epfBraid hm B p τ α h W c X' (t 0) (t n) N (∑ i ∈ range n, e i) := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty]
    exact epfBraid.solo epfClosed.same le_rfl
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => hx i (by omega))).join hb (hx n (by omega))
      (ht (Nat.zero_le _)) (ht (Nat.le_succ _))

lemma epfBraid.finish
    (hx : epfBraid hm B p τ α h W c (epfEventSet B a N U) a N N E) (he : E ≤ D) :
    epfCatalog hm B p τ α h c a N U D := by
  obtain ⟨I,Q,hI,hQ,hx⟩ := hx
  exact ⟨I,Q,hI.trans (Real.exp_le_exp.mpr he),hQ,fun j hj =>
    ⟨W,(hx j hj).mono (fun _ h => h) (fun _ h => h) he⟩⟩

end EPFBraid

section EPFBraidThin
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

noncomputable def epfSparseBill (B : Finset ℕ) (H : ℕ) (D E G : ℝ)
    (U : Finset ℕ) (u v : ℕ) :=
  500*D + 500*E + G + 144*epfHushRate B H 7*epfCount U u v + (2000+|epfSparseFixed B H|)

lemma epf_sparse_fit (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hg : 0 ≤ G)
    (X : ℝ → Prop) (H : ℕ) (U : Finset ℕ) (u v : ℕ) :
    epfFit B p τ (epfAlpha d) epdMargin X u v (D+5) (E+5)
      (E+5+G+epfSparseCap B H (epfSlice U u v) D)
      (epfSparseBill B H D E G U u v) := by
  have hn : 0 ≤ 144*epfHushRate B H 7*epfCount U u v := by
    have hu := epf_count_nonneg U u v
    unfold epfHushRate
    have hh := epf_grain_pos H 7
    positivity
  refine ⟨by linarith,by linarith,?_,?_⟩
  · unfold epfSparseBill
    linarith [abs_nonneg (epfSparseFixed B H)]
  intro x _
  have hx := epf_price_nn hb ht.floor_pos ht.floor_lt.le u v x
  have h₀ := abs_nonneg (epfSparseFixed B H)
  have h₁ := le_abs_self (epfSparseFixed B H)
  unfold epfSparseBill epdMargin
  unfold epfCount at hn ⊢
  constructor
  · linarith
  · unfold epfSparseCap epfAlpha
    split <;> linarith

lemma epf_event_sub {x : ℝ} (hx : epfEventSet B a N U x) (hu : a ≤ u) (hv : v ≤ N) :
    epfSupport B u v x ⊆ epfSlice U u v := by
  intro i hi
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hx (mem_filter.mpr ⟨Ico_subset_Ico hu hv hi,hf⟩)⟩

lemma epf_event_trim {x : ℝ} (hx : epfEventSet B a N U x) (hu : a ≤ u) (hv : v ≤ N) :
    epfSupport B u v x ⊆ U :=
  fun i hi => (epf_slice_mem.mp (epf_event_sub hx hu hv hi)).2.2

lemma epf_thin_braid (hb : epfModel B p) (ht : epfTriple B p d τ)
    (ha : a ≤ u) (hu : u ≤ v) (hv : v+10 ≤ m) (hv' : v ≤ N) (hh : 9 ≤ H)
    (hU : epfGuarded (epfSlice U u v) W u v (epfGuardLen H 7)) (hW : U ⊆ W)
    (hp : epfLocalPack B epfOnly W u v N D) (hd : 0 ≤ D)
    (hq : epfLocalPack B c W u v N E) (he : 0 ≤ E)
    (hr : epfRecordQuota B c (epfEventSet B a N U) u v G) (hg : 0 ≤ G) :
    epfBraid hm B p τ (epfAlpha d) epdMargin W c (epfEventSet B a N U)
      u v N (epfSparseBill B H D E G U u v) := by
  have hf := epf_sparse_fit hb ht hd he hg (epfEventSet B a N U) H U u v
  refine epfBraid.solo ⟨_,_,_,?_,hf⟩ hf.2.2.1
  exact epf_sparse_patch hb (epf_triple_bounded ht) (epf_triple_card ht)
    hu hv hv' hh (filter_subset _ _) hU hp hd hq hr
      (fun x hx => (epf_event_trim hx ha le_rfl).trans hW)
      (fun t ht => epf_event_sub ht ha hv')

end EPFBraidThin

section EPFBraidPay
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfRecords (B : Finset ℕ) (c : epfR → ℕ) (J : ℕ) (γ D C : ℝ) : Prop :=
  ∀ {U V : Finset ℕ} {a u v N : ℕ}, a ≤ u → u ≤ v → v ≤ N →
    epfOrdinary U V u v J γ →
    epfRecordQuota B c (epfEventSet B a N U) u v (C + D*epfCount V u v)

lemma epfDecodeAt.records (h : epfDecodeAt B c J γ D) :
    ∃ C : ℝ, 1 ≤ C ∧ epfRecords B c J γ D C := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  intro U V a u v N ha hu hv ho z z'
  obtain ⟨I,hI,hx⟩ := hh hu ho z z'
  exact ⟨I,hI,fun x he => hx x (fun i => epf_event_trim (he i) ha hv)⟩

def epfThinPay (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ)
    (c : epfR → ℕ) (J R : ℕ) (γ θ ε D C : ℝ) : Prop :=
  ∀ {m L : ℕ} [NeZero L] (hm : 2^m ∣ L)
      {I : Finset ℕ} {t : ℕ → ℕ} {U : Finset ℕ} {a N H : ℕ},
    N+10 ≤ m → epfWindows I t (fun i => t (i+1)) a N →
    (∀ i ∈ I, epfThinRun (epfThick U a N H γ) (t i) (t (i+1)) N) →
    ∃ e : ℕ → ℝ,
      (∀ i ∈ I, epfBraid hm B p τ (epfAlpha d) epdMargin
        (epfWideZone R N U (epfThick U a N H γ)) c
        (epfEventSet B a N U) (t i) (t (i+1)) N (e i)) ∧
      ∑ i ∈ I, e i ≤ θ*U.card + ε*(epfWideZone R N U (epfThick U a N H γ)).card +
        D*(epfExcess U a N J H γ).card + C*(epfLL (N-a)+I.card)

variable {I : Finset ℕ} {t : ℕ → ℕ} {P Q : ℕ → ℝ}
    {D' C' A γ' γ₀ : ℝ}

lemma epf_hush_nn (B : Finset ℕ) (H : ℕ) :
    0 ≤ 144*epfHushRate B H 7 := by
  unfold epfHushRate
  have hh := epf_grain_pos H 7
  positivity

lemma epf_sparse_sum (hw : epfWindows I t (fun i => t (i+1)) a N)
    (hθ : 144*epfHushRate B H 7 ≤ θ)
    (hP : ∑ i ∈ I, P i ≤ ε*W.card + D*(epfPreZone R V).card + C*(epfLL (N-a)+I.card))
    (hQ : ∑ i ∈ I, Q i ≤ ε*W.card + D'*(epfPreZone R V).card + C'*(epfLL (N-a)+I.card))
    (hd : 0 ≤ D) (hd' : 0 ≤ D') (hg : 0 ≤ G) (hA : 0 ≤ A) (U : Finset ℕ) :
    ∑ i ∈ I, epfSparseBill B H (P i) (Q i)
        (A + G*epfCount V (t i) (t (i+1))) U (t i) (t (i+1)) ≤
      θ*U.card + 1000*ε*W.card + (G+(500*D+500*D')*(R+1))*(V.card:ℝ) +
      (500*C+500*C'+A+2000+|epfSparseFixed B H|)*(epfLL (N-a)+I.card) := by
  have h₀ := mul_le_mul_of_nonneg_left (hw.charge U) (epf_hush_nn B H)
  have h₁ := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg U.card)
  have h₂ := mul_le_mul_of_nonneg_left (hw.charge V) hg
  have h₃ := mul_le_mul_of_nonneg_left (epf_pre_card R V) hd
  have h₄ := mul_le_mul_of_nonneg_left (epf_pre_card R V) hd'
  have hl : 0 ≤ epfLL (N-a) := zero_le_one.trans (epf_ll_one _)
  have h₅ : 0 ≤ (A+2000+|epfSparseFixed B H|)*epfLL (N-a) := by positivity
  simp only [epfSparseBill,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith

end EPFBraidPay

section EPFBraidLaw
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

variable {D' C' A γ' γ₀ : ℝ}

lemma epf_thin_pay (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hh : 9 ≤ H) (hR : R = epfGuardLen H 7)
    (hθ : 144*epfHushRate B H 7 ≤ θ)
    (hd : 0 ≤ D) (hd' : 0 ≤ D') (hg : 0 ≤ G) (hA : 0 ≤ A)
    (hγ : 0 ≤ γ) (hγ' : 0 ≤ γ') (h₀ : 0 ≤ γ₀) (hs : γ ≤ γ₀)
    (hs' : (R+1:ℝ)*γ ≤ γ'/2)
    (hJ : J ≤ k) (hk : (R:ℝ) ≤ γ'/2*k)
    (hr : epfRecords B c J γ₀ G A)
    (hp : epfPackPlan B epfOnly k γ' ε D C)
    (hq : epfPackPlan B c k γ' ε D' C') :
    epfThinPay B p d τ c J R γ θ (1000*ε) (G+(500*D+500*D')*(R+1))
      (500*C+500*C'+A+2000+|epfSparseFixed B H|) := by
  intro m L hL hm I t U a N Y hv hw hl
  let S := epfThick U a N Y γ
  let W := epfWideZone R N U S
  let V := epfExcess U a N J Y γ
  have ho : ∀ i ∈ I, epfOrdinary W (epfPreZone R V) (t i) (t (i+1)) k γ' :=
    fun i hi => (hl i hi).widen (hw.range i hi).1 (hw.range i hi).2.2 hγ hs' hγ' hJ hk
  obtain ⟨P,hP,hP'⟩ := hp hw ho
  obtain ⟨Q,hQ,hQ'⟩ := hq hw ho
  refine ⟨fun i => epfSparseBill B H (P i) (Q i)
    (A + G*epfCount V (t i) (t (i+1))) U (t i) (t (i+1)),?_,
    epf_sparse_sum hw hθ hP' hQ' hd hd' hg hA U⟩
  intro i hi
  obtain ⟨ha,hu,hv'⟩ := hw.range i hi
  have he := hr ha hu hv' ((hl i hi).original ha hv' hγ hs J)
  have hguard : epfGuarded (epfSlice U (t i) (t (i+1))) W (t i) (t (i+1))
      (epfGuardLen H 7) := hR ▸ (hl i hi).guarded U R
  exact epf_thin_braid hb ht ha hu (by omega) hv' hh hguard
    (Subset.trans subset_union_left epf_zone_sub) (hP _ hi).2 (hP _ hi).1
      (hQ _ hi).2 (hQ _ hi).1 he (add_nonneg hA (mul_nonneg hg (epf_count_nonneg _ _ _)))

end EPFBraidLaw

section EPFBraidTally
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfThickPay (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ)
    (c : epfR → ℕ) (b : ℕ) (ε : ℝ) : Prop :=
  ∀ {m L : ℕ} [NeZero L] (hm : 2^m ∣ L)
      {I : Finset ℕ} {t : ℕ → ℕ} {U S W : Finset ℕ} {a N n : ℕ},
    b*2^N ≤ 2^m → (∀ j : B, epfQ j N ∣ L) → S ⊆ W →
    epfRuns S a N n t → I ⊆ range n → (∀ i ∈ I, Ico (t i) (t (i+1)) ⊆ S) →
    ∃ e : ℕ → ℝ,
      (∀ i ∈ I, epfBraid hm B p τ (epfAlpha d) epdMargin W c
        (epfEventSet B a N U) (t i) (t (i+1)) N (e i)) ∧
      ∑ i ∈ I, e i ≤ ε*S.card + b*(I.card:ℝ)

lemma epdPatches.pay (hp : epdPatches B p d τ c ε) (he : 0 ≤ ε) :
    ∃ b : ℕ, 1 ≤ b ∧ epfThickPay B p d τ c b ε := by
  obtain ⟨b,hb,hp⟩ := hp
  refine ⟨b,hb,?_⟩
  intro m L hL hm I t U S W a N n hsize hq hsub ht hI hS
  refine ⟨fun i => (b:ℝ) + ε*epgWidth (t i) (t (i+1)),?_,?_⟩
  · intro i hi
    obtain ⟨_,hu,hv⟩ := (ht.of_sub hI).range i hi
    obtain ⟨T,X,hT,hX,hh⟩ := hp hm hsize hq hu hv W ((hS i hi).trans hsub)
    exact ⟨T,X,hT,fun x _ => hX x,fun j hj =>
      (hh j hj).mono (fun x hx => hx) (fun _ _ => trivial) le_rfl⟩
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (ht.dense_width hI hS) he]

variable {t : ℕ → ℕ} {X' : ℝ → Prop}

lemma epfBraid.split_sum {P' : ℕ → Prop} [DecidablePred P']
    {x y : ℕ → ℝ} (hb : epfModel B p) (ht : Monotone t)
    (hx : ∀ i ∈ (range n).filter P', epfBraid hm B p τ α h W c X'
      (t i) (t (i+1)) N (x i))
    (hy : ∀ i ∈ (range n).filter (fun j => ¬P' j), epfBraid hm B p τ α h W c X'
      (t i) (t (i+1)) N (y i)) :
    epfBraid hm B p τ α h W c X' (t 0) (t n) N
      ((∑ i ∈ (range n).filter P', x i) +
        ∑ i ∈ (range n).filter (fun j => ¬P' j), y i) := by
  rw [← sum_ite]
  apply epfBraid.chain hb ht
  intro i hi
  by_cases h : P' i
  · rw [if_pos h]
    exact hx _ (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
  · rw [if_neg h]
    exact hy _ (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)

end EPFBraidTally

section EPFBraidList
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

noncomputable def epfJointBill (U : Finset ℕ) (R a N J H : ℕ) (γ θ ε D C : ℝ) :=
  θ*U.card + ε*(epfWideZone R N U (epfThick U a N H γ)).card +
    ε*(epfThick U a N H γ).card + D*(epfExcess U a N J H γ).card +
    C*epfLL (N-a)

lemma epf_common_list (hb : epfModel B p)
    (hp : epfThinPay B p d τ c J R γ θ ε D C)
    (hd : epfThickPay B p d τ c b ε) (hC : 0 ≤ C)
    (hm : 2^m ∣ L) (hv : N+10 ≤ m) (hsize : b*2^N ≤ 2^m)
    (hq : ∀ j : B, epfQ j N ∣ L) (ha : a ≤ N) (U : Finset ℕ) (H : ℕ) :
    ∃ n : ℕ, (n:ℝ)*H ≤ 2*((epfThick U a N H γ).card:ℝ)+H ∧
      epfCatalog hm B p τ (epfAlpha d) epdMargin c a N U
        (epfJointBill U R a N J H γ θ ε D C + (C+b)*n) := by
  obtain ⟨n,t,ht,hnum⟩ := epf_thick_runs ha U H γ
  let S := epfThick U a N H γ
  let W := epfWideZone R N U S
  let P (i : ℕ) := Ico (t i) (t (i+1)) ⊆ S
  let I := (range n).filter P
  let I' := (range n).filter fun i => ¬ P i
  have hI : I ⊆ range n := filter_subset _ _
  have hI' : I' ⊆ range n := filter_subset _ _
  have hD (i) (hi : i ∈ I) : P i := (mem_filter.mp hi).2
  have hT (i) (hi : i ∈ I') : epfThinRun S (t i) (t (i+1)) N :=
    (ht.windows _ (mem_range.mp (hI' hi))).resolve_left (mem_filter.mp hi).2
  have hW : S ⊆ W := Subset.trans subset_union_right epf_zone_sub
  obtain ⟨x,hx,hx'⟩ := hd hm (U:=U) hsize hq hW ht hI hD
  obtain ⟨y,hy,hy'⟩ := hp hm hv (ht.of_sub hI') hT
  have hz := epfBraid.split_sum (P':=P) hb ht.mono hx hy
  rw [ht.start,ht.finish] at hz
  have hi : (I.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_card hI).trans (card_range _).le)
  have hi' : (I'.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_card hI').trans (card_range _).le)
  refine ⟨n,hnum,hz.finish ?_⟩
  unfold epfJointBill
  change (∑ i ∈ I, x i) + (∑ i ∈ I', y i) ≤ θ*U.card + ε*W.card + ε*S.card +
    D*(epfExcess U a N J H γ).card + C*epfLL (N-a)+(C+b)*n
  change ∑ i ∈ I', y i ≤ θ*U.card + ε*W.card + D*(epfExcess U a N J H γ).card +
    C*(epfLL (N-a)+I'.card) at hy'
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_left hi' hC]

lemma epfCatalog.mono (hx : epfCatalog hm B p τ α h c a N U E) (he : E ≤ D) :
    epfCatalog hm B p τ α h c a N U D := by
  obtain ⟨I,Q,hI,hQ,hx⟩ := hx
  refine ⟨I,Q,hI.trans (Real.exp_le_exp.mpr he),hQ,?_⟩
  intro i hi
  obtain ⟨W,hw⟩ := hx i hi
  exact ⟨W,hw.mono (fun _ h => h) (fun _ h => h) he⟩

end EPFBraidList

section EPFBraidWidth
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

noncomputable def epfZoneFactor (R : ℕ) (γ : ℝ) :=
  ((R:ℝ)+2)*(3/γ+1)

lemma epf_zone_factor_pos (R : ℕ) (hγ : 0 < γ) : 0 < epfZoneFactor R γ := by
  unfold epfZoneFactor; positivity

lemma epf_joint_size (hγ : 0 < γ) (hH : 0 < H) (U : Finset ℕ) (a N : ℕ) :
    ((epfThick U a N H γ).card:ℝ) ≤ 3/γ*U.card := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hγ,mul_comm]
  exact epf_thick_bound hγ.le hH _ _ _

lemma epf_joint_zone (hγ : 0 < γ) (hH : 0 < H) (U : Finset ℕ) (a N R : ℕ) :
    ((epfWideZone R N U (epfThick U a N H γ)).card:ℝ) + (epfThick U a N H γ).card ≤
      epfZoneFactor R γ*(U.card+1:ℝ) := by
  have hh := epf_joint_size hγ hH U a N
  refine (add_le_add (epf_zone_card R N U _) hh).trans ?_
  unfold epfZoneFactor
  have hz : 0 ≤ ((R:ℝ)+2)*(3/γ) + U.card + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (R+1:ℝ))]

lemma epf_joint_count (hγ : 0 < γ) (hH : 0 < H) (hC : 0 ≤ C)
    (hH' : 2*C*(3/γ) ≤ θ*H)
    (hn : (n:ℝ)*H ≤ 2*((epfThick U a N H γ).card:ℝ)+H) :
    C*n ≤ θ*U.card + C := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  have hh := epf_joint_size hγ hH U a N
  linarith [mul_le_mul_of_nonneg_left hn hC,mul_le_mul_of_nonneg_left hh hC,
    mul_le_mul_of_nonneg_right hH' (Nat.cast_nonneg U.card)]

lemma epf_joint_bill (hγ : 0 < γ) (hH : 0 < H) (hC : 0 ≤ C)
    (ht : 0 ≤ θ) (he : 0 ≤ ε) (hf : ε*epfZoneFactor R γ ≤ θ)
    (hH' : 2*(C+b)*(3/γ) ≤ θ*H)
    (hn : (n:ℝ)*H ≤ 2*((epfThick U a N H γ).card:ℝ)+H) (J : ℕ) (D : ℝ) :
    epfJointBill U R a N J H γ θ ε D C + (C+b)*n ≤
      3*θ*U.card + D*(epfExcess U a N J H γ).card + (θ+2*C+b)*epfLL (N-a) := by
  unfold epfJointBill
  have hc := epf_joint_count hγ hH (by positivity) hH' hn
  have hw := mul_le_mul_of_nonneg_left (epf_joint_zone hγ hH U a N R) he
  have hf' := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (U.card+1:ℝ))
  have hl := mul_le_mul_of_nonneg_left (epf_ll_one (N-a)) (by positivity : 0 ≤ θ+C+b)
  linarith

end EPFBraidWidth

section EPFBraidStage
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

def epfCatalogStage (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ)
    (τ γ θ D : ℝ) (J H : ℕ) (c : epfR → ℕ) (b : ℕ) (C : ℝ) : Prop :=
  ∀ {m L : ℕ} [NeZero L] (hm : 2^m ∣ L) {a N : ℕ},
    a ≤ N → b*2^N ≤ 2^m → (∀ j : B, epfQ j N ∣ L) →
    ∀ U : Finset ℕ, epfCatalog hm B p τ (epfAlpha d) epdMargin c a N U
      (3*θ*U.card + D*(epfExcess U a N J H γ).card + C*epfLL (N-a))

def epfCatalogPlan (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    ∀ J : ℕ, ∃ (H : ℕ) (c : epfR → ℕ) (b : ℕ) (C : ℝ),
      J ≤ H ∧ 0 ≤ C ∧ epfCatalogStage B p d τ γ θ D J H c b C

lemma epf_catalog_stage (hb : epfModel B p)
    (hp : epfThinPay B p d τ c J R γ θ ε D C)
    (hd : epfThickPay B p d τ c b ε) (hC : 0 ≤ C)
    (hγ : 0 < γ) (ht : 0 < θ) (he : 0 ≤ ε) (hf : ε*epfZoneFactor R γ ≤ θ) :
    ∃ (H b' : ℕ) (C' : ℝ), J ≤ H ∧ 0 ≤ C' ∧ epfCatalogStage B p d τ γ θ D J H c b' C' := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(C+b)*(3/γ)/θ)
  let H := k+J+1
  have hh : 0 < H := by unfold H;omega
  have hH : J ≤ H := by unfold H;omega
  have hH' : 2*(C+b)*(3/γ) ≤ θ*H := by
    rw [mul_comm θ,← div_le_iff₀ ht]
    exact hk.le.trans (Nat.cast_le.mpr (by unfold H;omega))
  refine ⟨H,max b (2^10),θ+2*C+b,hH,by positivity,?_⟩
  intro m L hL hm a N ha hsize hq U
  have hsize' := (Nat.mul_le_mul_right (2^N) (le_max_left _ _)).trans hsize
  have hv : N+10 ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [add_comm,pow_add]
    exact (Nat.mul_le_mul_right (2^N) (le_max_right _ _)).trans hsize
  obtain ⟨n,hn,hcat⟩ := epf_common_list hb hp hd hC hm hv hsize' hq ha U H
  exact hcat.mono (epf_joint_bill hγ hh hC ht.le he hf hH' hn J D)

lemma epf_hush_choose (B : Finset ℕ) (ht : 0 < θ) :
    ∃ H, 9 ≤ H ∧ 144*epfHushRate B H 7 ≤ θ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (144*(Fintype.card B:ℝ)*7/θ)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨k+9,by omega,?_⟩
  have hp : (2:ℝ)^k ≤ 2^(k+9-7) := pow_le_pow_right₀ one_le_two (by omega)
  have he := (div_lt_iff₀ ht).mp (hk.trans_le hp)
  unfold epfHushRate epfGrain
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end EPFBraidStage

section EPFBraidPlan
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i n j k l u v w N m L b H J d R : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ}
    {U V S W X Y : Finset ℕ} {D E F G K C τ α h γ δ ε θ : ℝ}

lemma epfPackPlan.lower {r : ℕ} {f : Fin r → ℕ}
    (hp : epfPackPlan B f k γ ε D C) (h : δ ≤ γ) :
    epfPackPlan B f k δ ε D C := by
  intro I t W V a N hw ho
  apply hp hw
  intro i hi x hx n hn hx'
  exact (ho i hi x hx n hn hx').trans (add_le_add_left
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)) _)

lemma epf_catalog_plan (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hd : epdRule B p d τ) (hh : epgHash B p τ) (hg : epfDecoder B) :
    epfCatalogPlan B p d τ := by
  intro θ hθ
  obtain ⟨H,hH,hH'⟩ := epf_hush_choose B hθ
  let R := epfGuardLen H 7
  obtain ⟨γ₀,G,h₀,hG,hr⟩ := hg
  obtain ⟨γ₁,D₁,h₁,hD₁,hp⟩ := epf_clock_law hb 1
  obtain ⟨γ₂,D₂,h₂,hD₂,hq⟩ := epf_clock_law hb 12
  let δ := min γ₁ γ₂
  let γ := min γ₀ (δ/2/(R+1))
  have hδ : 0 < δ := lt_min h₁ h₂
  have hγ : 0 < γ := lt_min h₀ (by positivity)
  have he : (R+1:ℝ)*γ ≤ δ/2 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  let ε := θ/epfZoneFactor R γ/1000
  have hf := epf_zone_factor_pos R hγ
  have hε : 0 < ε := by unfold ε;positivity
  have hε' : 1000*ε*epfZoneFactor R γ ≤ θ := by
    unfold ε
    field_simp
    exact le_rfl
  obtain ⟨ν,hν,hpatch⟩ := hd (1000*ε) (by positivity)
  refine ⟨γ,G+(500*D₁+500*D₂)*(R+1),hγ,by positivity,?_⟩
  intro J
  obtain ⟨M,hM,w,hr⟩ := hr J
  obtain ⟨c,hc,F,hF,hhash⟩ := hh ν hν M hM w
  obtain ⟨b,hb',hd'⟩ := (hpatch c (fun j => (hc j).1) F hF hhash).pay (by positivity)
  obtain ⟨A,hA,hrec⟩ := (hr c hc).records
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt ((R:ℝ)/(δ/2))
  let k := k₀+J
  have hJ : J ≤ k := Nat.le_add_left _ _
  have hk : (R:ℝ) ≤ δ/2*k := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact hk₀.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨C,hC,hP⟩ := hp.plan epfOnly k hε
  obtain ⟨C',hC',hQ⟩ := hq.plan c k hε
  have hthin : epfThinPay B p d τ c J R γ θ (1000*ε) (G+(500*D₁+500*D₂)*(R+1))
      (500*C+500*C'+A+2000+|epfSparseFixed B H|) := epf_thin_pay hb ht hH (show R = epfGuardLen H 7 from rfl) hH'
    hD₁.le hD₂.le hG.le (zero_le_one.trans hA) hγ.le hδ.le h₀.le
    (min_le_left γ₀ _) he hJ hk hrec (hP.lower (min_le_left γ₁ γ₂))
      (hQ.lower (min_le_right γ₁ γ₂))
  obtain ⟨Y,b',C'',hy,hC'',hcat⟩ := epf_catalog_stage hb hthin hd'
    (by linarith [abs_nonneg (epfSparseFixed B H)]) hγ hθ (by positivity) hε'
  exact ⟨Y,c,b',C'',hy,hC'',hcat⟩

end EPFBraidPlan

section EPFDeposit
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {c : epfR → ℕ} {H J b N U : ℕ} {θ γ P Q : ℝ}
variable (s : epfStory Ω B a K n m r v F D C δ)

noncomputable def epfStory.areaAt (γ : ℝ) (J j : ℕ) (ω : Ω) : ℝ :=
  (epfThickTier (s.table j ω) (epfBegin a v j) (v j) J γ).card

noncomputable def epfStory.area (γ : ℝ) (J j : ℕ) : ℝ := s.p.E (s.areaAt γ J j)
noncomputable def epfStory.deposit (R γ : ℝ) (J : ℕ) := epfDisc R n (s.area γ J)

lemma epfStory.areaAt_nn (γ : ℝ) (J j : ℕ) (ω : Ω) : 0 ≤ s.areaAt γ J j ω :=
  Nat.cast_nonneg _

lemma epfStory.table_bound (hω : 0 < s.p.w ω) (hj : j ≤ n)
    (hx : |s.theta ω| *2^a ≤ 1) :
    ((s.table j ω).card:ℝ) ≤ C*s.k ω j := by
  exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (s.small hω hj hx).2.2.2.2

lemma epfStory.areaAt_max (γ : ℝ) (J : ℕ) (hω : 0 < s.p.w ω) (hj : j ≤ n)
    (hx : |s.theta ω| *2^a ≤ 1) :
    s.areaAt γ J j ω ≤ C*s.k ω j := by
  exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (s.table_bound hω hj hx)

lemma epfStory.deposit_max (γ : ℝ) (J : ℕ) (hR : 0 ≤ R)
    (hx : ∀ ω, 0 < s.p.w ω → |s.theta ω| *2^a ≤ 1) :
    0 ≤ s.deposit R γ J ∧ s.deposit R γ J ≤ C*epfDisc R n s.spend := by
  constructor
  · apply epf_disc_nn hR
    intro i hi
    have hh := s.p.E_mono (f:=fun _ => 0) (g:=s.areaAt γ J i)
      (fun ω _ => s.areaAt_nn γ J i ω)
    rw [epLaw.E_zero] at hh
    exact hh
  · rw [← epf_disc_scale]
    apply epf_disc_mono hR
    intro i hi
    unfold epfStory.area epfStory.spend
    rw [← epLaw.mul_E]
    exact s.p.E_mono (fun ω h => s.areaAt_max γ J h hi (hx ω h))

noncomputable def epfStageCost (a : ℕ) (v : ℕ → ℕ) (J H : ℕ) (γ θ P Q : ℝ)
    (j : ℕ) (U : Finset ℕ) :=
  3*θ*U.card + P*(epfExcess U (epfBegin a v j) (v j) J H γ).card +
    Q*epfLL (v j-epfBegin a v j)

lemma epfStory.stage_cost (hx : |s.theta ω| *2^a ≤ 1) (hω : 0 < s.p.w ω)
    (hj : j ≤ n) (hv : Monotone v) (ha : a ≤ v 0)
    (hθ : 0 ≤ θ) (hq : 0 ≤ Q) (hJ : J ≤ H) (hP : 3*θ*C ≤ δ/4)
    (he : Q*epfLL (v n-a) + epfTagFee c δ ≤ δ/4*K) (hd : 0 ≤ δ)
    (γ P : ℝ) :
    epfStageCost a v J H γ θ P Q j (s.table j ω) + epfTagFee c δ ≤
      δ/2*s.k ω j + P*(s.areaAt γ J j ω - s.areaAt γ H j ω) := by
  have ha' : a ≤ epfBegin a v j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact ha.trans (hv (Nat.zero_le _))
  have hl := epf_ll_mono (show v j - epfBegin a v j ≤ v n - a by have hh := hv hj;omega)
  have hk := (s.small hω hj hx).1
  have hn := s.table_bound hω hj hx
  unfold epfStageCost epfStory.areaAt
  rw [epf_excess_card hJ]
  linarith [mul_le_mul_of_nonneg_left hl hq,mul_le_mul_of_nonneg_right hP
    ((Nat.cast_nonneg K).trans hk),mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ 3*θ),mul_le_mul_of_nonneg_left hk hd]

end EPFDeposit

section EPFDepositRule
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {c : epfR → ℕ} {H J b N U : ℕ} {θ γ P Q : ℝ}
variable (s : epfStory Ω B a K n m r v F D C δ)

lemma epf_disc_subtract (R : ℝ) (n : ℕ) (X Y : ℕ → ℝ) :
    epfDisc R n (fun i => X i - Y i) = epfDisc R n X - epfDisc R n Y := by
  simp only [epfDisc,mul_sub,sum_sub_distrib]

lemma epfStory.stage_expect (hx : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1)
    (hj : j ≤ n) (hv : Monotone v) (ha : a ≤ v 0)
    (hθ : 0 ≤ θ) (hq : 0 ≤ Q) (hJ : J ≤ H) (hP : 3*θ*C ≤ δ/4)
    (he : Q*epfLL (v n-a) + epfTagFee c δ ≤ δ/4*K) (hd : 0 ≤ δ)
    (γ P : ℝ) :
    epfLedgerError s.p
      (fun j ω => epfStageCost a v J H γ θ P Q j (s.table j ω)) c δ j ≤
      δ/2*s.spend j + P*(s.area γ J j - s.area γ H j) := by
  have hh := s.p.E_mono (f:=fun ω =>
    epfStageCost a v J H γ θ P Q j (s.table j ω) + epfTagFee c δ)
    (g:=fun ω => δ/2*s.k ω j + P*(s.areaAt γ J j ω - s.areaAt γ H j ω))
    (fun ω hω => s.stage_cost (hx ω hω) hω hj hv ha hθ hq hJ hP he hd γ P)
  rw [epLaw.E_add,epLaw.E_const,s.mass,one_mul,epLaw.E_add,
    epLaw.mul_E,epLaw.mul_E,epLaw.E_sub] at hh
  exact hh

lemma epfStory.stage_apply (hx : ∀ ω, 0 < s.p.w ω → |s.theta ω| * 2^a ≤ 1)
    (hv : Monotone v) (ha : a ≤ v 0) (hθ : 0 ≤ θ)
    (hq : 0 ≤ Q) (hJ : J ≤ H) (hP : 3*θ*C ≤ δ/4)
    (he : Q*epfLL (v n-a) + epfTagFee c δ ≤ δ/4*K) (hd : 0 < δ)
    (hR : 0 ≤ R) (hdrop : P*(s.deposit R γ J - s.deposit R γ H) ≤
      δ/2*epfDisc R n s.spend)
    (hcat : epfCatalogStage B p d τ γ θ P J H c b Q)
    (hsize : b*2^(v n) ≤ 2^m) (hmesh : ∀ j : B, epfQ j (v n) ∣ L) :
    Nonempty (epfLedger s p τ (epfAlpha d) epdMargin R hm) := by
  have hα : 3/2 ≤ epfAlpha d := by unfold epfAlpha;split <;> norm_num
  have hα' : epfAlpha d ≤ 2 := by unfold epfAlpha;split <;> norm_num
  refine s.ledger_of_catalog (c:=c) hx hα hα' hd ha hv (epfStageCost a v J H γ θ P Q) ?_ ?_
  · intro j hj ω _
    have ha' : epfBegin a v j ≤ v j := by
      cases j with
      | zero => exact ha
      | succ j => exact hv (Nat.le_succ j)
    exact hcat hm ha'
      ((Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0 < 2) (hv hj))).trans hsize)
      (fun i => dvd_trans (epf_power_dvd _ (hv hj)) (hmesh i)) _
  · refine (epf_disc_mono (n:=n) hR
      (Y:=fun j => δ/2*s.spend j + P*(s.area γ J j - s.area γ H j))
      (fun j hj => s.stage_expect hx hj hv ha hθ hq hJ hP he hd.le γ P)).trans ?_
    rw [epf_disc_add,epf_disc_scale,epf_disc_scale,epf_disc_subtract]
    unfold epfStory.deposit at hdrop
    linarith

end EPFDepositRule
