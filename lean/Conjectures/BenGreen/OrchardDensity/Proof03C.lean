import Conjectures.BenGreen.OrchardDensity.Proof03B

noncomputable section
section
namespace OrchardRoots.Homot
open Finset Products
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem incidence_sparse (k B C : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V), S.card ≤ B*n →
      C * (∑ g ∈ S, (hits P Q g).card) < n^2 := by
  let F := 2*C*(B+1)
  obtain ⟨N,hN⟩ := rich_sparse (V:=V) k F (2*C) (by unfold F; positivity)
  refine ⟨N+1,?_⟩
  intro n hn P Q pn qn cp cq S sn
  let A := S.filter (Rich P Q n F)
  have small : 2*C*A.card < n :=
    hN n (by omega) P Q pn qn cp cq A (fun _ h => (mem_filter.mp h).2)
  have bounded : F*(∑ g ∈ S, (hits P Q g).card) ≤ S.card*n + A.card*(F*n) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ g ∈ S, (n + if Rich P Q n F g then F*n else 0) := by
        apply sum_le_sum
        intro g _
        split
        · exact le_add_left (Nat.mul_le_mul_left _ ((card_filter_le ..).trans pn))
        · rename_i h
          rw [add_zero]
          exact (lt_of_not_ge h).le
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [A]
  have pos : 0 < n := by omega
  have dbl : 2*C*(∑ g ∈ S, (hits P Q g).card) < 2*n^2 := by
    apply lt_of_mul_lt_mul_left (a := B+1) _ (by positivity)
    calc
      _ = F*(∑ g ∈ S, (hits P Q g).card) := by unfold F; ring
      _ ≤ _ := bounded
      _ ≤ B*n*n + A.card*(F*n) := Nat.add_le_add_right (Nat.mul_le_mul_right _ sn) _
      _ = B*n*n + (2*C*A.card)*((B+1)*n) := by unfold F; ring
      _ < B*n*n + n*((B+1)*n) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right small (by positivity)) _
      _ ≤ _ := by nlinarith [sq_nonneg (n:ℤ)]
  rw [mul_assoc] at dbl
  exact lt_of_mul_lt_mul_left dbl (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem list_sparse {I Z : Type*} [DecidableEq Z] (k B M C : ℕ) (hm : 0 < M) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Finset V) (S : Finset I) (U : Finset Z) (p : I → Finset Z),
      P.card ≤ n → Capped P k → S.card ≤ n^2 → U.card ≤ M*n^2 →
      (∀ i ∈ S, p i ⊆ U) →
      (∀ i ∈ S, ∃ (T : Finset I) (g : I → Homot V), T.card ≤ B*n ∧ Set.InjOn g (↑T) ∧
        ∀ j ∈ S, (p i ∩ p j).Nonempty → j ∈ T ∧
          (p i ∩ p j).card ≤ (hits P P (g j)).card) →
      C * (∑ i ∈ S, (p i).card) < n^3 := by
  obtain ⟨N,hN⟩ := incidence_sparse (V := V) k B (C^2*M) (by positivity)
  refine ⟨N+1,?_⟩
  intro n hn P S U p pn cap sn un sub geom
  have pos : 0 < n := by omega
  let w := fun i j => (p i ∩ p j).card
  have row (i : I) (hi : i ∈ S) : C^2*M*(∑ j ∈ S, w i j) < n^2 := by
    obtain ⟨T,g,tb,inj,h⟩ := geom i hi
    have hit := hN n (by omega) P P pn pn cap cap (T.image g) (card_image_le.trans tb)
    rw [sum_image inj] at hit
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hit
    have le : (∑ j ∈ S, w i j) = ∑ j ∈ S.filter (fun j => (p i ∩ p j).Nonempty), w i j := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split
      · rfl
      · rename_i hj
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hj)
    rw [le]
    refine le_trans (sum_le_sum (g := fun j => (hits P P (g j)).card)
      (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2)) ?_
    exact sum_le_sum_of_subset (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1)
  have all : C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j) < n^4 := by
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]; positivity
    rw [mul_sum]
    calc
      _ < ∑ _ ∈ S, n^2 := sum_lt_sum_of_nonempty ne row
      _ = S.card*n^2 := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ sn
      _ = _ := by ring
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*(∑ i ∈ S, (p i).card)^2 := mul_pow ..
    _ ≤ C^2*((M*n^2)*(∑ i ∈ S, ∑ j ∈ S, w i j)) :=
      Nat.mul_le_mul_left _ ((overlap_sq S U p sub).trans (Nat.mul_le_mul_right _ un))
    _ = n^2*(C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j)) := by ring
    _ < n^2*n^4 := Nat.mul_lt_mul_of_pos_left all (by positivity)
    _ = _ := by ring
end OrchardRoots.Homot
end
section
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Plane := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Space := ℝ × Plane
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cut (Q : Finset Plane) (a b c : ℝ) :=
  Q.filter fun z => a*z.1+b*z.2=c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma line_parameter {a b c : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) {z w x : Plane} (zw : z ≠ w)
    (hz : a*z.1+b*z.2=c) (hw : a*w.1+b*w.2=c) (hx : a*x.1+b*x.2=c) :
    ∃ t : ℝ, x = z + t • (w-z) := by
  by_cases f : w.1 = z.1
  · have s : w.2 ≠ z.2 := fun e => zw (Prod.ext f.symm e.symm)
    have zero : b*(w.2-z.2) = 0 := by rw [f] at hw; linarith
    obtain rfl := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr s)
    have nz : a ≠ 0 := ab.resolve_right (not_not.mpr rfl)
    have e : x.1 = z.1 := mul_left_cancel₀ nz (by linarith)
    refine ⟨(x.2-z.2)/(w.2-z.2),Prod.ext ?_ ?_⟩
    · simp [e,f]
    · change x.2 = z.2 + (x.2-z.2)/(w.2-z.2)*(w.2-z.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr s)]
      ring
  · have nz : b ≠ 0 := by
      intro e
      have na : a ≠ 0 := ab.resolve_right (by simp [e])
      apply f
      exact mul_left_cancel₀ na (by rw [e] at hw hz; linarith)
    refine ⟨(x.1-z.1)/(w.1-z.1),Prod.ext ?_ ?_⟩
    · change x.1 = z.1 + (x.1-z.1)/(w.1-z.1)*(w.1-z.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr f)]
      ring
    · change x.2 = z.2 + (x.1-z.1)/(w.1-z.1)*(w.2-z.2)
      have ne := sub_ne_zero.mpr f
      field_simp
      apply mul_left_cancel₀ nz
      linear_combination (w.1-z.1)*hx - (x.1-z.1)*hw + (x.1-w.1)*hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SecantBound : Prop :=
  ∀ B : ℕ, 0 < B → ∃ M : ℕ, 0 < M ∧
    ∀ n : ℕ, 2*B ≤ n → ∀ Q : Finset Plane, Q.card ≤ n^2 →
      ∃ U : Finset (Finset Plane), U.card ≤ M*n ∧
        ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → n ≤ B*(cut Q a b c).card →
          cut Q a b c ∈ U
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lift (d : Plane) : Space := (1,d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dir (p r : Space) : Plane := (p.1-r.1)⁻¹ • (p.2-r.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def valid (D : Finset Plane) (p r : Space) : Prop :=
  p.1 ≠ r.1 ∧ dir p r ∈ D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma along {p r : Space} (h : p.1 ≠ r.1) :
    p-r = (p.1-r.1) • lift (dir p r) := by
  ext <;> simp [dir,lift,← mul_smul,sub_ne_zero.mpr h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sec (d e : Plane) : Plane :=
  let m := (e.2-d.2)/(e.1-d.1)
  (m,d.2-m*d.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Through (z d : Plane) : Prop := d.2 = z.1*d.1 + z.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma first (d e : Plane) : Through (sec d e) d := by
  unfold Through sec
  dsimp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma second {d e : Plane} (ne : d.1 ≠ e.1) : Through (sec d e) e := by
  unfold Through sec
  dsimp
  have h := sub_ne_zero.mpr ne.symm
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma unique_sec {z w d e : Plane} (ne : d.1 ≠ e.1) (zd : Through z d)
    (ze : Through z e) (wd : Through w d) (we : Through w e) : z = w := by
  unfold Through at *
  have eq : z.1 = w.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linarith
  exact Prod.ext eq (by rw [eq] at zd; linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma through_line {T : Finset Plane} {z : Plane} (on : ∀ d ∈ T, Through z d) :
    ∀ d ∈ T, ∃ t : ℝ, d = ((0,z.2) : Plane) + t • ((1,z.1) : Plane) := by
  intro d hd
  refine ⟨d.1,Prod.ext (by simp) ?_⟩
  have h := on d hd
  unfold Through at h
  simp [h,add_comm,mul_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def separated (D : Finset Plane) : Prop := Set.InjOn (fun d : Plane => d.1) (↑D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def secants (D : Finset Plane) := (D ×ˢ D).image fun z => sec z.1 z.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def residue (p : Space) (z : Plane) := p.2.2-p.2.1*z.1-p.1*z.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma res_lift (s : ℝ) (d : Plane) (z : Plane) :
    residue (s • lift d) z = s * residue (lift d) z := by
  simp [residue,lift]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma res_sub (p q : Space) (z : Plane) :
    residue (p-q) z = residue p z - residue q z := by
  simp [residue]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma zero_iff (d z : Plane) : residue (lift d) z = 0 ↔ Through z d := by
  simp only [residue,lift,Through]
  constructor <;> intro e <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pencil (D : Finset Plane) (p q : Space) :=
  cut (secants D) (p.2.1-q.2.1) (p.1-q.1) (p.2.2-q.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_pencil {p q : Space} {D : Finset Plane} {z : Plane} :
    z ∈ pencil D p q ↔ z ∈ secants D ∧ residue p z = residue q z := by
  rw [pencil,cut,mem_filter]
  simp only [residue]
  constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sec_pencil {p q r : Space} {D : Finset Plane} (sep : separated D)
    (hp : valid D p r) (hq : valid D q r) (ne : dir p r ≠ dir q r) :
    sec (dir p r) (dir q r) ∈ pencil D p q := by
  refine mem_pencil.mpr ⟨mem_image.mpr ⟨(dir p r,dir q r),mem_product.mpr ⟨hp.2,hq.2⟩,rfl⟩,?_⟩
  let z := sec (dir p r) (dir q r)
  have h (x : Space) (m : x.1 ≠ r.1) (on : Through z (dir x r)) :
      residue x z = residue r z := by
    rw [← sub_eq_zero,← res_sub,along m,res_lift,(zero_iff ..).mpr on,mul_zero]
  exact (h p hp.1 (first ..)).trans (h q hq.1
    (second (fun e => ne (sep hp.2 hq.2 e)))).symm
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def chords (D Z : Finset Plane) :=
  (D ×ˢ D).filter fun de => de.1.1 ≠ de.2.1 ∧ sec de.1 de.2 ∈ Z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def readLine (a b c : ℝ) (d : Plane) :=
  let m := (c-b*d.2)/(a-b*d.1)
  (m,d.2-m*d.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma recover_line {a b c : ℝ} {z d : Plane} (h : Through z d)
    (m : a*z.1+b*z.2=c) (ne : a-b*d.1 ≠ 0) : readLine a b c d = z := by
  unfold Through at h
  have eq : (c-b*d.2)/(a-b*d.1) = z.1 := by
    apply (div_eq_iff ne).mpr
    linear_combination -m - b*h
  unfold readLine
  dsimp
  rw [eq]
  exact Prod.ext rfl (by dsimp; linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma chords_bound {D Q : Finset Plane} {k : ℕ} (cap : Capped D k)
    {a b : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    (chords D (cut Q a b c)).card ≤ 2*D.card*k := by
  let atD := fun d => D.filter fun e => Through (readLine a b c d) e
  let B := fun d : Plane => (atD d).image fun e => (d,e)
  let T := D.biUnion B
  have sz : T.card ≤ D.card*k := by
    refine card_biUnion_le.trans ?_
    have localBound (d : Plane) (_ : d ∈ D) : (B d).card ≤ k := by
      refine card_image_le.trans (cap (atD d) (filter_subset ..) _ _
        (through_line (z := readLine a b c d) ?_))
      exact fun _ h => (mem_filter.mp h).2
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum localBound
  have member {d e z : Plane} (hd : d ∈ D) (he : e ∈ D)
      (p : Through z d) (q : Through z e) (m : a*z.1+b*z.2=c)
      (ne : a-b*d.1 ≠ 0) : (d,e) ∈ T := by
    refine mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩,rfl⟩⟩
    rwa [recover_line p m ne]
  have inc : chords D (cut Q a b c) ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨d,e⟩ h
    obtain ⟨hm,nz,inZ⟩ := mem_filter.mp h
    obtain ⟨hd,he⟩ := mem_product.mp hm
    have nz' : d.1 ≠ e.1 := nz
    have m := (mem_filter.mp inZ).2
    by_cases t : a-b*d.1 = 0
    · have ne : a-b*e.1 ≠ 0 := by
        intro u
        have bn : b ≠ 0 := by
          intro h
          have an := ab.resolve_right (by simp [h])
          exact an (by rw [h] at t; linarith)
        exact nz' (mul_left_cancel₀ bn (by linarith))
      exact mem_union_right _ (mem_image.mpr ⟨(e,d),
        member he hd (second nz') (first ..) m ne,rfl⟩)
    · exact mem_union_left _ (member hd he (first ..) (second nz') m t)
  exact (card_le_card inc).trans (((card_union_le ..).trans
    (Nat.add_le_add sz (card_image_le.trans sz))).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Key := Finset Plane × Plane × Plane
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def codes (D : Finset Plane) (U : Finset (Finset Plane)) : Finset Key :=
  U.biUnion fun Z => (chords D Z).image fun x => (Z,x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma codes_bound {D : Finset Plane} {k : ℕ} (cap : Capped D k)
    {U : Finset (Finset Plane)}
    (pencils : ∀ Z ∈ U, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Z = cut (secants D) a b c) :
    (codes D U).card ≤ U.card*(2*D.card*k) := by
  refine card_biUnion_le.trans ?_
  have sizes (Z : Finset Plane) (hz : Z ∈ U) :
      ((chords D Z).image fun x => (Z,x)).card ≤ 2*D.card*k := by
    obtain ⟨_,_,c,ab,rfl⟩ := pencils Z hz
    exact card_image_le.trans (chords_bound cap ab c)
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum sizes
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma has_normal {p q : Space} {D : Finset Plane} (pq : p ≠ q)
    (ne : (pencil D p q).Nonempty) : p.2.1-q.2.1 ≠ 0 ∨ p.1-q.1 ≠ 0 := by
  by_contra! eq
  obtain ⟨r,s⟩ := eq
  obtain ⟨z,hz⟩ := ne
  have c : (p.2.1-q.2.1)*z.1+(p.1-q.1)*z.2=p.2.2-q.2.2 :=
    (mem_filter.mp hz).2
  exact pq (Prod.ext (sub_eq_zero.mp s) (Prod.ext (sub_eq_zero.mp r)
    (by rw [r,s] at c; linarith)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem available_codes (st : SecantBound) (k B : ℕ) (hk : 0 < k) (hb : 0 < B) :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ 2*B, ∀ D : Finset Plane, D.card ≤ n → Capped D k →
      ∃ U : Finset Key, U.card ≤ M*n^2 ∧
        ∀ (p q : Space), p ≠ q → n ≤ B*(pencil D p q).card →
          ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 → sec d e ∈ pencil D p q →
            (pencil D p q,d,e) ∈ U := by
  obtain ⟨L,hL,thm⟩ := st B hb
  refine ⟨L*2*k,by positivity,?_⟩
  intro n hn D dn cap
  have qn : (secants D).card ≤ n^2 :=
    card_image_le.trans (by rw [card_product,sq]; exact Nat.mul_le_mul dn dn)
  obtain ⟨Z,sz,cov⟩ := thm n hn (secants D) qn
  let U := Z.filter fun u => ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ u = cut (secants D) a b c
  refine ⟨codes D U,?_,?_⟩
  · refine (codes_bound cap (U := U) (fun _ h => (mem_filter.mp h).2)).trans ?_
    have su : U.card ≤ L*n := (card_filter_le ..).trans sz
    exact (Nat.mul_le_mul su (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 dn))).trans_eq
      (by ring)
  intro p q pq big d hd e he ne h
  have m := has_normal pq (show (pencil D p q).Nonempty from ⟨_,h⟩)
  refine mem_biUnion.mpr ⟨pencil D p q,mem_filter.mpr ⟨cov _ _ _ m big,
    ⟨_,_,_,m,rfl⟩⟩,mem_image.mpr ⟨(d,e),mem_filter.mpr
    ⟨mem_product.mpr ⟨hd,he⟩,ne,h⟩,rfl⟩⟩
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Base := Space × Space
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def direction (x : Base) := dir x.1 x.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def height (x : Base) := x.1.1 - x.2.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def factor (x y : Base) :=
  if height x ≠ 0 ∧ height y ≠ 0 then height y / height x else 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma factor_ne (x y : Base) : factor x y ≠ 0 := by
  unfold factor
  split
  · rename_i h
    exact div_ne_zero h.2 h.1
  · exact one_ne_zero
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def move (x y : Base) : Homot Space :=
  ⟨factor x y,y.2 - factor x y • x.2,factor_ne x y⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma move_right (x y : Base) : (move x y).atPoint x.2 = y.2 := by
  change y.2 - factor x y • x.2 + factor x y • x.2 = y.2
  exact sub_add_cancel ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma factor_eq {D : Finset Plane} {x y : Base}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2) :
    factor x y * height x = height y := by
  have a : height x ≠ 0 := sub_ne_zero.mpr vx.1
  have b : height y ≠ 0 := sub_ne_zero.mpr vy.1
  rw [factor,if_pos ⟨a,b⟩,div_mul_cancel₀ _ a]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma move_eq {x y : Base} {p q : Space} (h : q - y.2 = factor x y • (p-x.2)) :
    (move x y).atPoint p = q := by
  change y.2 - factor x y • x.2 + factor x y • p = q
  rw [smul_sub] at h
  rw [← sub_add_cancel q y.2,h]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma move_left {D : Finset Plane} {x y : Base}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2)
    (e : direction x = direction y) : (move x y).atPoint x.1 = y.1 := by
  apply move_eq
  rw [along vy.1,along vx.1,← mul_smul]
  change height y • lift (direction y) = (factor x y * height x) • lift (direction x)
  rw [factor_eq vx vy,e]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma moves_injective {D : Finset Plane} {x : Base} (vx : valid D x.1 x.2)
    {T : Finset Base} (prop : ∀ y ∈ T, valid D y.1 y.2 ∧ direction x = direction y) :
    Set.InjOn (move x) (↑T) := by
  intro y hy z hz h
  obtain ⟨vy,ey⟩ := prop y hy
  obtain ⟨vz,ez⟩ := prop z hz
  exact Prod.ext (by rw [← move_left vx vy ey,h,move_left vx vz ez])
    (by rw [← move_right x y,h,move_right x z])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def code (x : Base) (q : Space) (D : Finset Plane) : Key :=
  (pencil D x.1 q,direction x,dir q x.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma ratio {D : Finset Plane} {x : Base} {q : Space} {z : Plane}
    (vx : valid D x.1 x.2) (vq : valid D q x.2) (m : z ∈ pencil D x.1 q) :
    height x * residue (lift (direction x)) z =
      (q.1-x.2.1) * residue (lift (dir q x.2)) z := by
  have h : residue (x.1-x.2) z = residue (q-x.2) z := by
    rw [res_sub,res_sub,(mem_pencil.mp m).2]
  rw [along vx.1,along vq.1,res_lift,res_lift] at h
  exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma ratio_nz {D : Finset Plane} {x : Base} {q : Space}
    (vx : valid D x.1 x.2) (vq : valid D q x.2)
    (ne : (direction x).1 ≠ (dir q x.2).1) (two : 2 ≤ (pencil D x.1 q).card) :
    ∃ z ∈ pencil D x.1 q, residue (lift (dir q x.2)) z ≠ 0 := by
  by_contra! h
  have eq (z : Plane) (mz : z ∈ pencil D x.1 q) : Through z (direction x) := by
    apply (zero_iff ..).mp
    have a := ratio vx vq mz
    rw [h z mz,mul_zero] at a
    exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr vx.1)
  obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp two
  exact uw (unique_sec ne (eq u hu) ((zero_iff ..).mp (h u hu))
    (eq w hw) ((zero_iff ..).mp (h w hw)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sync {D : Finset Plane} {x y : Base} {q q' : Space}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2)
    (vq : valid D q x.2) (vq' : valid D q' y.2)
    (ne : (direction x).1 ≠ (dir q x.2).1) (two : 2 ≤ (pencil D x.1 q).card)
    (e : code x q D = code y q' D) :
    (move x y).atPoint q = q' := by
  have p : pencil D x.1 q = pencil D y.1 q' := congrArg Prod.fst e
  have d : direction x = direction y := congrArg (fun k => k.2.1) e
  have w : dir q x.2 = dir q' y.2 := congrArg (fun k => k.2.2) e
  obtain ⟨z,hz,r⟩ := ratio_nz vx vq ne two
  have a := ratio vx vq hz
  have b := ratio vy vq' (p ▸ hz : z ∈ pencil D y.1 q')
  rw [← d,← w,← factor_eq vx vy,mul_assoc,a,← mul_assoc] at b
  have eq := mul_right_cancel₀ r b
  apply move_eq
  rw [along vq'.1,along vq.1,w,← mul_smul,eq]
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma in_direction {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (p : Space) (d : Plane) (h : ∀ q ∈ T, ∃ s : ℝ, q-p = s • lift d) :
    T.card ≤ k := by
  apply cap T sub p (lift d)
  intro q hq
  obtain ⟨s,e⟩ := h q hq
  exact ⟨s,by rw [← e,add_sub_cancel]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fixed_start {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (p : Space) (d : Plane) (h : ∀ q ∈ T, p.1 ≠ q.1 ∧ dir p q = d) : T.card ≤ k := by
  apply in_direction cap sub p d
  intro q hq
  obtain ⟨a,b⟩ := h q hq
  exact ⟨-(p.1-q.1),by rw [neg_smul,← b,← along a,neg_sub]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fixed_end {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (r : Space) (d : Plane) (h : ∀ q ∈ T, q.1 ≠ r.1 ∧ dir q r = d) : T.card ≤ k := by
  apply in_direction cap sub r d
  intro q hq
  obtain ⟨a,b⟩ := h q hq
  exact ⟨q.1-r.1,by rw [← b,← along a]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def active (D : Finset Plane) (n B : ℕ) (p q r : Space) : Prop :=
  valid D p r ∧ valid D q r ∧ dir p r ≠ dir q r ∧ n ≤ B*(pencil D p q).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def options (D : Finset Plane) (n B : ℕ) (P : Finset Space) (x : Base) :=
  P.filter fun q => active D n B x.1 q x.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def labels (D : Finset Plane) (n B : ℕ) (P : Finset Space) (x : Base) : Finset Key :=
  (options D n B P x).image fun q => code x q D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma options_bound {P : Finset Space} {D : Finset Plane} {k : ℕ} (cap : Capped P k)
    (n B : ℕ) (x : Base) :
    (options D n B P x).card ≤ k*(labels D n B P x).card := by
  apply card_le_mul_card_image
  intro z _
  refine fixed_end cap (Subset.trans (filter_subset ..) (filter_subset ..)) x.2 z.2.2 ?_
  intro q hq
  obtain ⟨u,e⟩ := mem_filter.mp hq
  have v : active D n B x.1 q x.2 := (mem_filter.mp u).2
  exact ⟨v.2.1.1,congrArg (fun s => s.2.2) e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma options_rich {D : Finset Plane} {n B : ℕ} {p q r : Space} (hb : 0 < B)
    (large : 2*B ≤ n) (h : active D n B p q r) :
    2 ≤ (pencil D p q).card :=
  Nat.le_of_mul_le_mul_right ((large.trans h.2.2.2).trans_eq (Nat.mul_comm ..)) hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma overlap {P : Finset Space} {D : Finset Plane} {n B : ℕ} (sep : separated D)
    (hb : 0 < B) (large : 2*B ≤ n) (x y : Base) :
    (labels D n B P x ∩ labels D n B P y).card ≤
      (hits P P (move x y)).card := by
  apply card_le_card_of_surjOn (fun q => code x q D)
  intro u hu
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp a
  obtain ⟨w,hw,e⟩ := mem_image.mp b
  obtain ⟨qp,h⟩ := mem_filter.mp hq
  obtain ⟨wp,t⟩ := mem_filter.mp hw
  have non : (direction x).1 ≠ (dir q x.2).1 :=
    fun eq => h.2.2.1 (sep h.1.2 h.2.1.2 eq)
  have eq := sync h.1 t.1 h.2.1 t.2.1 non (options_rich hb large h) e.symm
  exact ⟨q,mem_hits.mpr ⟨qp,by rw [eq]; exact wp⟩,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def peers (P R : Finset Space) (D : Finset Plane) (x : Base) :=
  (P ×ˢ R).filter fun y =>
    valid D x.1 x.2 ∧ valid D y.1 y.2 ∧ direction x = direction y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma peers_bound (P R : Finset Space) {k : ℕ} (cap : Capped R k)
    (D : Finset Plane) (x : Base) :
    (peers P R D x).card ≤ k*P.card := by
  let S := peers P R D x
  refine (card_le_mul_card_image S (f := Prod.fst) k ?_).trans (Nat.mul_le_mul_left _
    (card_le_card (image_subset_iff.mpr fun _ h =>
      (mem_product.mp (mem_filter.mp h).1).1)))
  intro p _
  let T := S.filter fun y => y.1 = p
  have inj : Set.InjOn (fun y : Base => y.2) (↑T) := by
    intro y hy z hz e
    exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) e
  rw [← card_image_of_injOn inj]
  refine fixed_start cap (image_subset_iff.mpr ?_) p (direction x) ?_
  · exact fun _ h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  intro r hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨m,e⟩ := mem_filter.mp hy
  have h := (mem_filter.mp m).2
  rw [← e]
  exact ⟨h.2.1.1,h.2.2.symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma match_inj (P R : Finset Space) (D : Finset Plane) (x : Base) :
    Set.InjOn (move x) (↑(peers P R D x)) := by
  intro y hy z hz e
  have h := (mem_filter.mp hy).2
  exact moves_injective h.1
    (T := peers P R D x) (fun _ hu => (mem_filter.mp hu).2.2) hy hz e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma matching {P R : Finset Space} {D : Finset Plane} {n B : ℕ} (x y : Base)
    (hy : y ∈ P ×ˢ R) (h : (labels D n B P x ∩ labels D n B P y).Nonempty) :
    y ∈ peers P R D x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp a
  obtain ⟨w,hw,e⟩ := mem_image.mp b
  exact mem_filter.mpr ⟨hy,(mem_filter.mp hq).2.1,(mem_filter.mp hw).2.1,
    congrArg (fun l => l.2.1) e.symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem active_sparse (st : SecantBound) (k B C : ℕ) (hk : 0 < k) (hb : 0 < B) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(∑ x ∈ P ×ˢ R, (options D n B P x).card) < n^3 := by
  obtain ⟨M,hm,cov⟩ := available_codes st k B hk hb
  obtain ⟨N,hN⟩ := list_sparse (V:=Space) (I:=Base) (Z:=Key) k k M (C*k) hm (by positivity)
  refine ⟨max N (2*B),?_⟩
  intro n hn P R D pn rn dn cp cr cd sep
  have large := (le_max_right ..).trans hn
  obtain ⟨U,um,big⟩ := cov n large D dn cd
  have inside : ∀ x ∈ P ×ˢ R, labels D n B P x ⊆ U := by
    intro x _ t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have h := (mem_filter.mp hq).2
    have ne : x.1 ≠ q := fun e => h.2.2.1 (by rw [e])
    exact big x.1 q ne h.2.2.2 _ h.1.2 _ h.2.1.2
      (fun e => h.2.2.1 (sep h.1.2 h.2.1.2 e))
      (sec_pencil sep h.1 h.2.1 h.2.2.1)
  have sn : (P ×ˢ R).card ≤ n^2 := by rw [card_product,sq]; exact Nat.mul_le_mul pn rn
  have bound := hN n ((le_max_left ..).trans hn) P (P ×ˢ R) U (labels D n B P)
    pn cp sn um inside (fun x _ => ⟨peers P R D x,move x,
      (peers_bound P R cr D x).trans (Nat.mul_le_mul_left k pn),match_inj P R D x,
      fun y hy h => ⟨matching x y hy h,overlap sep hb large x y⟩⟩)
  refine lt_of_le_of_lt ?_ bound
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact sum_le_sum fun x _ => options_bound cp n B x
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset Products
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def neighbors (R : Finset Space) (D : Finset Plane) (p : Space) :=
  R.filter fun r => valid D p r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def common (R : Finset Space) (D : Finset Plane) (p q : Space) :=
  neighbors R D p ∩ neighbors R D q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def edges (P R : Finset Space) (D : Finset Plane) :=
  (P ×ˢ R).filter fun x => valid D x.1 x.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_common {R : Finset Space} {D : Finset Plane} {p q r : Space} :
    r ∈ common R D p q ↔ r ∈ R ∧ valid D p r ∧ valid D q r := by
  simp only [common,neighbors,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma collinear_exception {R : Finset Space} {D : Finset Plane} {k : ℕ} (cap : Capped R k)
    {p q : Space} (pq : p ≠ q) :
    ((common R D p q).filter fun r => dir p r = dir q r).card ≤ k := by
  apply cap _ (fun _ h => (mem_common.mp (mem_filter.mp h).1).1) p (p-q)
  intro r hr
  obtain ⟨m,e⟩ := mem_filter.mp hr
  obtain ⟨_,hp,hq⟩ := mem_common.mp m
  let u := p.1-r.1
  let v := q.1-r.1
  have a : p-r = u • lift (dir p r) := along hp.1
  have b : q-r = v • lift (dir p r) := by rw [e]; exact along hq.1
  have z : p-q = (u-v) • lift (dir p r) := by
    rw [sub_smul,← a,← b]
    module
  have uv : u-v ≠ 0 := by
    intro h
    apply pq
    rw [h,zero_smul] at z
    exact sub_eq_zero.mp z
  refine ⟨-(u/(u-v)),?_⟩
  rw [z,neg_smul,← mul_smul,div_mul_cancel₀ _ uv,← a]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma same_secant {R : Finset Space} {D : Finset Plane} {k : ℕ} (cr : Capped R k)
    (cd : Capped D k) (p : Space) (z : Plane) :
    (R.filter fun r => valid D p r ∧ Through z (dir p r)).card ≤ k^2 := by
  let X := R.filter fun r => valid D p r ∧ Through z (dir p r)
  rw [sq]
  have le : (X.image (dir p)).card ≤ k := by
    refine cd _ (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2.1.2)) _ _
      (through_line (z:=z) ?_)
    intro x hx
    obtain ⟨r,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2.2
  refine (card_le_mul_card_image X k (f := dir p) ?_).trans (Nat.mul_le_mul_left k le)
  intro d _
  apply fixed_start cr (Subset.trans (filter_subset ..) (filter_subset ..)) p d
  exact fun _ h => ⟨(mem_filter.mp (mem_filter.mp h).1).2.1.1,(mem_filter.mp h).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma local_bound {R : Finset Space} {D : Finset Plane} {k n B : ℕ} (cr : Capped R k)
    (cd : Capped D k) (sep : separated D) (rn : R.card ≤ n) (p q : Space) :
    B*(common R D p q).card ≤
      B*(R.filter (active D n B p q)).card + (B*k+n*k^2) + (if p=q then B*n else 0) := by
  by_cases eq : p = q
  · rw [if_pos eq]
    exact le_add_left (Nat.mul_le_mul_left _
      ((card_le_card (show common R D p q ⊆ R from fun _ h => (mem_common.mp h).1)).trans rn))
  rw [if_neg eq,add_zero]
  let T := (common R D p q).filter fun r => dir p r = dir q r
  let F := R.filter (active D n B p q)
  let E := (common R D p q).filter fun r => dir p r ≠ dir q r
  have a : T.card ≤ k := collinear_exception cr eq
  have z : (common R D p q).card ≤ T.card+E.card := by
    refine (card_le_card (t := T ∪ E) ?_).trans (card_union_le ..)
    intro r hr
    by_cases e : dir p r = dir q r
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,e⟩)
  have b : B*E.card ≤ B*F.card+n*k^2 := by
    by_cases big : n ≤ B*(pencil D p q).card
    · refine le_add_right (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨rm,hp,hq⟩ := mem_common.mp m
      exact mem_filter.mpr ⟨rm,hp,hq,h,big⟩
    let C := fun z => R.filter fun r => valid D p r ∧ Through z (dir p r)
    have inc : E ⊆ (pencil D p q).biUnion C := by
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨rm,hp,hq⟩ := mem_common.mp m
      exact mem_biUnion.mpr ⟨_,sec_pencil sep hp hq h,mem_filter.mpr ⟨rm,hp,first ..⟩⟩
    have sz : E.card ≤ (pencil D p q).card*k^2 := by
      refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
      simpa only [sum_const,Nat.nsmul_eq_mul] using
        sum_le_sum (s := pencil D p q) (fun s _ => same_secant cr cd p s)
    apply le_add_left
    exact (Nat.mul_le_mul_left _ sz).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (lt_of_not_ge big).le)
  change B*(common R D p q).card ≤ B*F.card + (B*k+n*k^2)
  have w := Nat.mul_le_mul_left B (z.trans (Nat.add_le_add_right a E.card))
  rw [mul_add] at w
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma common_bound {P R : Finset Space} {D : Finset Plane} {k n B : ℕ} (cr : Capped R k)
    (cd : Capped D k) (sep : separated D) (pn : P.card ≤ n) (rn : R.card ≤ n) :
    B*(∑ p ∈ P, ∑ q ∈ P, (common R D p q).card) ≤
      B*(∑ x ∈ P ×ˢ R, (options D n B P x).card) + B*(k+1)*n^2 + k^2*n^3 := by
  have main : (∑ p ∈ P, ∑ q ∈ P, (R.filter (active D n B p q)).card) =
      ∑ x ∈ P ×ˢ R, (options D n B P x).card := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := R) (active D n B p)
  have eqn : (∑ p ∈ P, ∑ q ∈ P, if p=q then B*n else 0) = P.card*(B*n) := by
    simp
  have le := sum_le_sum (s := P) (fun p _ => sum_le_sum (s := P)
    (fun q _ => local_bound (B:=B) cr cd sep rn p q))
  simp only [sum_add_distrib,← mul_sum,main,eqn] at le
  refine le.trans ?_
  simp only [sum_const,Nat.nsmul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (B*k+n*k^2) (Nat.mul_le_mul pn pn),
    Nat.mul_le_mul_right (B*n) pn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma energy (P R : Finset Space) (D : Finset Plane) :
    (edges P R D).card^2 ≤ R.card * ∑ p ∈ P, ∑ q ∈ P, (common R D p q).card := by
  have e : (edges P R D).card = ∑ p ∈ P, (neighbors R D p).card := by
    simp only [edges,neighbors,card_filter,sum_product]
  rw [e]
  exact overlap_sq P R _ (fun _ _ => filter_subset ..)
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma combine {n C k B m t u : ℕ} (pos : 0 < n)
    (hb : 0 < B) (le : 4*C^2*k^2 ≤ B) (large : 4*C^2*(k+1) ≤ n)
    (cs : m^2 ≤ n*t) (count : B*t ≤ B*u+B*(k+1)*n^2+k^2*n^3)
    (few : 2*C^2*u < n^3) : C*m < n^2 := by
  have one : 4*C^2*(B*(k+1)*n^2) ≤ B*n^3 := by
    calc
      _ = (B*n^2)*(4*C^2*(k+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ large).trans_eq (by ring)
  have two : 4*C^2*(k^2*n^3) ≤ B*n^3 := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ le
  have three : 4*C^2*(B*u) < 2*B*n^3 := by
    rw [show 4*C^2*(B*u) = 2*B*(2*C^2*u) by ring]
    exact Nat.mul_lt_mul_of_pos_left few (by positivity)
  have main : C^2*t < n^3 := by
    apply lt_of_mul_lt_mul_left (a := 4*B) _ (by positivity)
    calc
      _ = 4*C^2*(B*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ count
      _ < _ := by nlinarith only [one,two,three]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*m^2 := mul_pow ..
    _ ≤ C^2*(n*t) := Nat.mul_le_mul_left _ cs
    _ = n*(C^2*t) := by ring
    _ < n*n^3 := Nat.mul_lt_mul_of_pos_left main pos
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse_separated (st : SecantBound) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(edges P R D).card < n^2 := by
  let B := 4*C^2*k^2
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨N,lim⟩ := active_sparse st k B (2*C^2) hk hb (by positivity)
  refine ⟨max N (4*C^2*(k+1)),?_⟩
  intro n hn P R D pn rn dn cp cr cd sep
  have large := (le_max_right ..).trans hn
  have pos : 0 < n := lt_of_lt_of_le (by positivity) large
  have few := lim n ((le_max_left ..).trans hn) P R D pn rn dn cp cr cd sep
  exact combine pos hb le_rfl large ((energy P R D).trans (Nat.mul_le_mul_right _ rn))
    (common_bound cr cd sep pn rn) few
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma vertical_bound {D : Finset Plane} {k : ℕ} (cap : Capped D k) (x : ℝ) :
    (D.filter fun d => d.1 = x).card ≤ k := by
  apply cap _ (filter_subset ..) (x,0) (0,1)
  intro p hp
  refine ⟨p.2,?_⟩
  ext <;> simp [(mem_filter.mp hp).2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma separated_sublist (D : Finset Plane) {k : ℕ} (cap : Capped D k) (w : Plane → ℕ) :
    ∃ E ⊆ D, separated E ∧ (∑ d ∈ D, w d) ≤ k*∑ d ∈ E, w d := by
  let X := D.image fun d => d.1
  let F := fun x => D.filter fun d => d.1 = x
  have claim : ∀ x ∈ X, ∃ d ∈ F x, ∀ e ∈ F x, w e ≤ w d := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact exists_max_image _ w ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  choose! g hg high using claim
  have fst : ∀ x ∈ X, (g x).1 = x := fun _ hx => (mem_filter.mp (hg _ hx)).2
  have inj : Set.InjOn g (↑X) := by
    intro x hx y hy eq
    exact (fst x hx).symm.trans ((congrArg Prod.fst eq).trans (fst y hy))
  refine ⟨X.image g,image_subset_iff.mpr (fun _ h => (mem_filter.mp (hg _ h)).1),?_,?_⟩
  · intro d hd e he eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact congrArg g ((fst x hx).symm.trans (eq.trans (fst y hy)))
  rw [sum_image inj, mul_sum]
  have sum : (∑ x ∈ X, ∑ d ∈ F x, w d) = ∑ d ∈ D, w d := by
    exact sum_fiberwise_of_maps_to (g := fun d : Plane => d.1)
      (fun _ h => mem_image_of_mem _ h) w
  rw [← sum]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ _ ∈ F x, w (g x) := sum_le_sum (high x hx)
    _ = (F x).card * w (g x) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (vertical_bound cap x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reduce_vertical (P R : Finset Space) {D : Finset Plane} {k : ℕ} (cap : Capped D k) :
    ∃ E ⊆ D, separated E ∧ (edges P R D).card ≤ k*(edges P R E).card := by
  let T := (P ×ˢ R).filter fun x => x.1.1 ≠ x.2.1
  let w := fun d => (T.filter fun x => direction x = d).card
  have count (Z : Finset Plane) : (∑ d ∈ Z, w d) = (edges P R Z).card := by
    refine (sum_card_fiberwise_eq_card_filter T Z direction).trans ?_
    congr 1
    rw [show T = (P ×ˢ R).filter (fun x => x.1.1 ≠ x.2.1) from rfl,filter_filter]
    unfold edges valid direction
    exact congrArg (fun inst => @filter _ (fun x : Base => x.1.1 ≠ x.2.1 ∧ dir x.1 x.2 ∈ Z)
      inst (P ×ˢ R)) (Subsingleton.elim _ _)
  obtain ⟨E,sub,sep,le⟩ := separated_sublist D cap w
  rw [count,count] at le
  exact ⟨E,sub,sep,le⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_bound_of_secants (st : SecantBound) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 := by
  obtain ⟨N,h⟩ := sparse_separated st k (C*k) hk (by positivity)
  refine ⟨N,?_⟩
  intro n hn P R D pn rn dn cp cr cd
  obtain ⟨E,sub,sep,bound⟩ := reduce_vertical P R cd
  have ce : Capped E k := fun T ht => cd T (Subset.trans ht sub)
  have s := h n hn P R E pn rn ((card_le_card sub).trans dn) cp cr ce sep
  rw [mul_assoc] at s
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) s
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weighted (s : Plane → ℝ) (x : Plane) : Space := s x • lift x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma weighted_injective {A : Finset Plane} {s : Plane → ℝ} (ns : ∀ x ∈ A, s x ≠ 0) :
    Set.InjOn (weighted s) (↑A) := by
  intro x hx y _ e
  have a : s x = s y := by simpa [weighted,lift] using congrArg Prod.fst e
  have b : s x • x = s y • y := congrArg Prod.snd e
  rw [← a] at b
  have r : s x • (x-y) = 0 := by rw [smul_sub,b,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp r).resolve_left (ns x hx))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma project {x y z : Plane} {s : Plane → ℝ} {t : ℝ} (ns : s z ≠ 0)
    (e : weighted s z = weighted s x + t • (weighted s y - weighted s x)) :
    ∃ v : ℝ, z = x + v • (y-x) := by
  have a : s z = s x + t*(s y-s x) := by
    simpa [weighted,lift] using congrArg Prod.fst e
  have b : s z • z = s x • x + t • (s y • y-s x • x) := congrArg Prod.snd e
  have w : s z • (z-x) = (t*s y) • (y-x) := by
    rw [smul_sub,b,a]
    module
  refine ⟨(s z)⁻¹*(t*s y),?_⟩
  rw [mul_smul,← w,inv_smul_smul₀ ns]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reparametrize {V : Type*} [AddCommGroup V] [Module ℝ V] {x y z p v : V}
    (ne : x ≠ y) {s t u : ℝ} (a : x = p + s • v)
    (b : y = p + t • v) (c : z = p + u • v) :
    ∃ r : ℝ, z = x + r • (y-x) := by
  have h : t-s ≠ 0 := sub_ne_zero.mpr (fun h => ne (by rw [a,b,h]))
  refine ⟨(u-s)/(t-s),?_⟩
  have e : y-x = (t-s) • v := by rw [a,b]; module
  rw [e,← mul_smul,div_mul_cancel₀ _ h,a,c]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_cap {A : Finset Plane} {s : Plane → ℝ} {k : ℕ} (hk : 0 < k)
    (cap : Capped A k) (ns : ∀ x ∈ A, s x ≠ 0) :
    Capped (A.image (weighted s)) k := by
  intro T sub p v line
  let X := A.filter fun x => weighted s x ∈ T
  have size : T.card ≤ X.card := by
    apply card_le_card_of_surjOn (weighted s)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hy)
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  by_cases tiny : T.card ≤ 1
  · exact tiny.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ((not_le.mp tiny).trans_le size)
  obtain ⟨ax,tx⟩ := mem_filter.mp hx
  obtain ⟨ay,ty⟩ := mem_filter.mp hy
  have diff : weighted s x ≠ weighted s y := fun e => ne (weighted_injective ns ax ay e)
  refine size.trans (cap X (filter_subset ..) x (y-x) ?_)
  intro z hz
  obtain ⟨az,tz⟩ := mem_filter.mp hz
  obtain ⟨_,a⟩ := line _ tx
  obtain ⟨_,b⟩ := line _ ty
  obtain ⟨_,c⟩ := line _ tz
  obtain ⟨_,e⟩ := reparametrize diff a b c
  exact project (ns z az) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma weighted_edge {A : Finset Plane} {s t : Plane → ℝ} {x z y : Plane}
    (ax : x ∈ A) (az : z ∈ A) (ay : y ∈ A) (ne : x ≠ z) (sx : s x ≠ 0)
    (eq : s x • (x-y) = t z • (z-y)) :
    (weighted s x,weighted t z) ∈ edges (A.image (weighted s)) (A.image (weighted t)) A := by
  have nz : s x - t z ≠ 0 := by
    intro e
    have d : s x • (x-z) = 0 := by
      rw [← sub_eq_zero.mp e] at eq
      rw [show x-z = (x-y)-(z-y) by module,smul_sub,eq,sub_self]
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left sx))
  have h : (weighted s x).1 - (weighted t z).1 = s x - t z := by simp [weighted,lift]
  have d : (weighted s x).2 - (weighted t z).2 = (s x - t z) • y := by
    change s x • x - t z • z = _
    linear_combination (norm := module) eq
  have e : dir (weighted s x) (weighted t z) = y := by
    rw [dir,h,d,inv_smul_smul₀ nz]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ax,mem_image_of_mem _ az⟩,
    sub_ne_zero.mp ?_,?_⟩
  · rwa [h]
  · rw [e]
    exact ay
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def agreements (A : Finset Plane) (s t : Plane → ℝ) : Finset (Plane × Plane) :=
  (A ×ˢ A).filter fun xz => xz.1 ≠ xz.2 ∧
    ∃ y ∈ A, s xz.1 • (xz.1-y) = t xz.2 • (xz.2-y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem agreement_bound {A : Finset Plane} {s t : Plane → ℝ}
    (ns : ∀ x ∈ A, s x ≠ 0) (nt : ∀ x ∈ A, t x ≠ 0) :
    (agreements A s t).card ≤ (edges (A.image (weighted s)) (A.image (weighted t)) A).card := by
  refine card_le_card_of_injOn (fun xz => (weighted s xz.1,weighted t xz.2)) ?_ ?_
  · intro a ha
    obtain ⟨mem,ne,y,ay,eq⟩ := mem_filter.mp ha
    obtain ⟨ax,az⟩ := mem_product.mp mem
    exact weighted_edge ax az ay ne (ns _ ax) eq
  intro a ha b hb e
  obtain ⟨ax,az⟩ := mem_product.mp (mem_filter.mp ha).1
  obtain ⟨bx,bz⟩ := mem_product.mp (mem_filter.mp hb).1
  exact Prod.ext (weighted_injective ns ax bx (congrArg Prod.fst e))
    (weighted_injective nt az bz (congrArg Prod.snd e))
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset Erdos1069 EuclideanGeometry
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coord : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cut_is_line (Q : Finset Plane) (a b c : ℝ) (ab : a ≠ 0 ∨ b ≠ 0)
    (sz : 2 ≤ (cut Q a b c).card) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsLine L ∧
      cut Q a b c = Q.filter (fun x => coord.symm x ∈ L) := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp sz
  let L := line[ℝ,coord.symm z,coord.symm w]
  refine ⟨L,Erdos211.isLine_pair (coord.symm.injective.ne ne),?_⟩
  have ez := (mem_filter.mp hz).2
  have ew := (mem_filter.mp hw).2
  change a*z.1+b*z.2=c at ez
  change a*w.1+b*w.2=c at ew
  ext x
  unfold cut
  rw [mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro e
    obtain ⟨t,eq⟩ := line_parameter ab ne ez ew e
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨t,?_⟩
    simp only [eq,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub]
    abel
  · intro h
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    have eq := congrArg coord ht
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub,
      LinearEquiv.apply_symm_apply] at eq
    rw [← eq]
    change a * (t*(w.1-z.1)+z.1) + b*(t*(w.2-z.2)+z.2) = c
    linear_combination t*ew + (1-t)*ez
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma upper_lines (B : ℕ) (hb : 0 < B) : ∃ M : ℕ, 0 < M ∧
    ∀ n ≥ 2*B, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card = n^2 →
      (richLines s (n/B)).ncard ≤ M*n := by
  obtain ⟨C,hc,h⟩ := OMA.SzTrotterSolution
  obtain ⟨K,hK⟩ := exists_nat_gt C
  have kpos : 0 < K := by exact_mod_cast hc.trans hK
  refine ⟨K*(2*B)^3,by positivity,?_⟩
  intro n hn s card
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  have hk : 0 < n/B := by omega
  have le : n ≤ 2*B*(n/B) := by
    have lt := (Nat.div_lt_iff_lt_mul hb).mp (show n/B < n/B+1 by omega)
    nlinarith [Nat.mul_le_mul_left B two]
  have hkn : ((n/B:ℕ):ℝ) ≤ Real.sqrt ((n^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
    exact_mod_cast Nat.div_le_self n B
  have bound := (le_div_iff₀ (by positivity : 0 < ((n/B:ℕ):ℝ)^3)).mp
    (h _ _ _ card two hkn)
  have aux : (richLines s (n/B)).ncard*(n/B)^3 ≤ K*(n^2)^2 := by
    exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right hK.le (by positivity))
  apply Nat.le_of_mul_le_mul_right (c := (n/B)^3) _ (by positivity)
  calc
    _ ≤ _ := aux
    _ = (K*n)*n^3 := by ring
    _ ≤ (K*n)*(2*B*(n/B))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dual_bound : SecantBound := by
  intro B hb
  obtain ⟨M,hm,bound⟩ := upper_lines B hb
  refine ⟨M,hm,?_⟩
  intro n hn Q qn
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  obtain ⟨s,sub,sz⟩ := Infinite.exists_superset_card_eq (Q.image coord.symm)
    (n^2) (card_image_le.trans qn)
  let F := richLines_finite s two
  let trace := fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => Q.filter fun x => coord.symm x ∈ L
  refine ⟨F.toFinset.image trace,card_image_le.trans ?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ F]
    exact bound n hn _ sz
  intro a b c ab big
  have lo : n/B ≤ (cut Q a b c).card := by
    apply Nat.div_le_of_le_mul
    exact big
  obtain ⟨L,isline,eq⟩ := cut_is_line Q a b c ab (two.trans lo)
  refine mem_image.mpr ⟨L,Set.Finite.mem_toFinset _ |>.mpr ?_,eq.symm⟩
  refine ⟨isline,lo.trans ?_⟩
  have inc : (↑((cut Q a b c).image coord.symm) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [eq] at hy
    obtain ⟨ym,yl⟩ := mem_filter.mp hy
    exact ⟨sub (mem_image_of_mem _ ym),yl⟩
  have u := Set.ncard_le_ncard inc (s.finite_toSet.inter_of_left _)
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ coord.symm.injective] using u
end
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Spatial
open Finset
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_edges {P R : Finset Space} {D : Finset Plane} {p r : Space} :
    (p,r) ∈ edges P R D ↔ p ∈ P ∧ r ∈ R ∧
      ∃ d ∈ D, ∃ t : ℝ, t ≠ 0 ∧ p-r = t • lift d := by
  rw [edges,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨hp,hr⟩,h⟩
    exact ⟨hp,hr,dir p r,h.2,p.1-r.1,sub_ne_zero.mpr h.1,along h.1⟩
  · rintro ⟨hp,hr,d,hd,t,nt,eq⟩
    have fst : p.1-r.1 = t := by simpa [lift] using congrArg Prod.fst eq
    have snd : p.2-r.2 = t • d := congrArg Prod.snd eq
    have e : dir p r = d := by rw [dir,fst,snd,inv_smul_smul₀ nt]
    exact ⟨⟨hp,hr⟩,sub_ne_zero.mp (fst ▸ nt),e.symm ▸ hd⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 :=
  direction_bound_of_secants dual_bound k C hk hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_little_o (k : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k →
      ((edges P R D).card : ℝ) < ε * (n : ℝ)^2 := by
  obtain ⟨C,hc⟩ := exists_nat_gt ε⁻¹
  have pos : (0:ℝ) < C := (inv_pos.mpr he).trans hc
  obtain ⟨N,hN⟩ := direction_sparse k C hk (by exact_mod_cast pos)
  refine ⟨N,?_⟩
  intro n hn P R D pn rn dn cp cr cd
  have h := hN n hn P R D pn rn dn cp cr cd
  have s : (1:ℝ) ≤ C*ε := by
    rw [← div_le_iff₀ he,one_div]
    exact hc.le
  apply lt_of_mul_lt_mul_left (a := (C:ℝ)) _ pos.le
  calc
    _ < (n:ℝ)^2 := by exact_mod_cast h
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem agreement_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ s t : Plane → ℝ, (∀ x ∈ A, s x ≠ 0) → (∀ x ∈ A, t x ≠ 0) →
      C*(agreements A s t).card < n^2 := by
  obtain ⟨N,hN⟩ := direction_sparse k C hk hc
  refine ⟨N,?_⟩
  intro n hn A an cap s t ns nt
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (agreement_bound ns nt))
    (hN n hn _ _ _ (card_image_le.trans an) (card_image_le.trans an) an
      (lift_cap hk cap ns) (lift_cap hk cap nt) cap)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def pairsWithRatio (A : Finset Plane) (r : Plane → Plane → ℝ) :=
  (A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧
    ∃ y ∈ A, p.1-y = r p.1 p.2 • (p.2-y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def balanced (A : Finset Plane) (r : Plane → Plane → ℝ) (a b : Plane) :=
  (pairsWithRatio A r).filter fun p =>
    r p.1 p.2 * r a b = r p.1 b * r a p.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma balanced_subset {A : Finset Plane} {r : Plane → Plane → ℝ}
    (nz : ∀ x ∈ A, ∀ z ∈ A, r x z ≠ 0) {a b : Plane} (hb : b ∈ A) :
    balanced A r a b ⊆ agreements A (fun x => r a b / r x b) (r a) := by
  intro p hp
  obtain ⟨m,h⟩ := mem_filter.mp hp
  obtain ⟨xz,ne,y,hy,e⟩ := mem_filter.mp m
  have u := nz _ (mem_product.mp xz).1 _ hb
  have eq : r a b / r p.1 b * r p.1 p.2 = r a p.2 := by
    field_simp
    nlinarith only [h]
  exact mem_filter.mpr ⟨xz,ne,y,hy,by rw [e,← mul_smul,eq]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rectangle_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ r : Plane → Plane → ℝ, (∀ x ∈ A, ∀ z ∈ A, r x z ≠ 0) →
      C*(∑ x ∈ A ×ˢ A, (balanced A r x.1 x.2).card) < n^4 := by
  obtain ⟨N,hN⟩ := agreement_sparse k C hk hc
  refine ⟨N+1,?_⟩
  intro n hn A an cap r nz
  have pos : 0 < n := by omega
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e]; positivity
  rw [mul_sum]
  calc
    _ < ∑ _ ∈ A ×ˢ A, n^2 := by
      apply sum_lt_sum_of_nonempty (ne.product ne)
      intro x hx
      obtain ⟨ha,hb⟩ := mem_product.mp hx
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (balanced_subset nz hb)))
        (hN n (by omega) A an cap _ _ (fun y hy => div_ne_zero (nz _ ha _ hb) (nz _ hy _ hb))
          (nz _ ha))
    _ = A.card*A.card*n^2 := by rw [sum_const,card_product,Nat.nsmul_eq_mul]
    _ ≤ n*n*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul an an)
    _ = _ := by ring
end OrchardRoots.Spatial
end
section
namespace OrchardRoots.Motion
open Finset Spatial
open scoped Classical
noncomputable section
variable {ι I : Type} {A : Finset P} {S : Finset I} {X Z : I → ι → P}
  {Y : I → P} {W : I → ι → ℝ} {n K k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coord : Fin 3 → P → ℝ := ![fun _ => 1, Prod.fst, Prod.snd]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coord_mixes (i : Fin 3) : mixes (coord i) := by
  rintro a b _ t rfl
  fin_cases i
  · change (1:ℝ) = t*1 + (1-t)*1
    ring
  · rfl
  · rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coord_nonzero (a b : P) (t : ℝ) :
    ∃ i, a = b ∨ t * coord i a - coord i b ≠ 0 := by
  by_cases ne : a = b
  · exact ⟨0,Or.inl ne⟩
  by_cases e : t = 1
  · subst t
    by_cases h : a.1 = b.1
    · refine ⟨2,Or.inr fun eq => ne (Prod.ext h ?_)⟩
      change 1*a.2-b.2 = 0 at eq
      linarith
    refine ⟨1,Or.inr fun eq => h ?_⟩
    change 1*a.1-b.1 = 0 at eq
    linarith
  refine ⟨0,Or.inr fun eq => e ?_⟩
  change t*1-1 = 0 at eq
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma label_function (S : Finset I) (x : I → ι → P) (j : ι)
    (same : ∀ a ∈ S, ∀ b ∈ S, ∀ i, x a i = x b i → x a = x b)
    (val : (ι → P) → ℝ) (nz : ∀ a ∈ S, val (x a) ≠ 0) :
    ∃ u : P → ℝ, (∀ p, u p ≠ 0) ∧ ∀ a ∈ S, u (x a j) = val (x a) := by
  have h (p : P) : ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, x a j = p → t = val (x a) := by
    by_cases e : ∃ b ∈ S, x b j = p
    · obtain ⟨b,hb,rfl⟩ := e
      exact ⟨_,nz b hb,fun a ha eq => congrArg val (same b hb a ha j eq.symm)⟩
    exact ⟨1,one_ne_zero,fun a ha eq => (e ⟨a,ha,eq⟩).elim⟩
  choose u nu he using h
  exact ⟨u,nu,fun a ha => he _ a ha rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scalar_weights {a b s : ℝ} (an : a ≠ 0) (bn : b ≠ 0) (w : P)
    (e : s*a = (1-s)*b) :
    a⁻¹ • ((1-s) • w) = (-b⁻¹) • ((-s) • w) := by
  rw [← mul_smul,← mul_smul]
  congr 1
  field_simp
  linear_combination -e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma weighted_pairs (o : Table A S X Z Y W) (i j : ι) (ij : i ≠ j)
    (a b : (ι → P) → ℝ) (an : ∀ r ∈ S, a (X r) ≠ 0)
    (eq : ∀ r ∈ S, W r j * a (X r) = (1-W r j) * b (Z r)) :
    ∃ u v : P → ℝ, (∀ p, u p ≠ 0) ∧ (∀ p, v p ≠ 0) ∧
      S.card ≤ (agreements A u v).card := by
  have bn (r) (hr : r ∈ S) : b (Z r) ≠ 0 := by
    intro h
    have e := eq r hr
    rw [h,mul_zero] at e
    exact mul_ne_zero ((o.cell r hr).nz j) (an r hr) e
  obtain ⟨u,nu,hu⟩ := label_function S X j o.sameX (fun x => (a x)⁻¹)
    (fun r hr => inv_ne_zero (an r hr))
  obtain ⟨v,nv,hv⟩ := label_function S Z j o.sameZ (fun z => -(b z)⁻¹)
    (fun r hr => neg_ne_zero.mpr (inv_ne_zero (bn r hr)))
  refine ⟨u,v,nu,nv,card_le_card_of_injOn (fun r => (X r j,Z r j)) ?_ ?_⟩
  · intro r hr
    have c := o.cell r hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨o.mx r hr j,o.mz r hr j⟩,
      c.separated ij.symm,Y r,o.my r hr,?_⟩
    change u (X r j) • (X r j - Y r) = v (Z r j) • (Z r j - Y r)
    rw [hu r hr,hv r hr,(c.on j).1,(c.on j).2]
    exact scalar_weights (an r hr) (bn r hr) _ (eq r hr)
  intro r hr q hq e
  exact o.pair r hr q hq (o.sameX r hr q hq j (congrArg Prod.fst e))
    (o.sameZ r hr q hq j (congrArg Prod.snd e))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem separate (o : Table A S X Z Y W) (hn : 0 < n) (d : n^2 ≤ K*S.card)
    (i j : ι) (ij : i ≠ j) (f g : (ι → P) → ℝ)
    (e : ∀ r ∈ S, W r i = f (X r) * W r j)
    (h : ∀ r ∈ S, 1-W r i = g (Z r) * (1-W r j)) :
    ∃ u v : P → ℝ, (∀ p, u p ≠ 0) ∧ (∀ p, v p ≠ 0) ∧
      n^2 ≤ K * 3 * (agreements A u v).card := by
  choose l hl using fun r => coord_nonzero (X r i) (X r j) (f (X r))
  obtain ⟨m,T,ts,mass,good⟩ := color l hn d
  rw [Fintype.card_fin] at mass
  let a := fun x => f x * coord m (x i) - coord m (x j)
  let b := fun z => coord m (z j) - g z * coord m (z i)
  have nz (r) (hr : r ∈ T) : a (X r) ≠ 0 := by
    unfold a
    rw [← good r hr]
    exact (hl r).resolve_left ((o.cell r (ts hr)).distinct.ne ij)
  have eq (r) (hr : r ∈ T) : W r j * a (X r) = (1-W r j) * b (Z r) := by
    have e' := (o.cell r (ts hr)).equation (e r (ts hr)) (coord_mixes m)
    rw [h r (ts hr)] at e'
    unfold a b
    linear_combination e'
  obtain ⟨u,v,nu,nv,bound⟩ := weighted_pairs (o.sub ts) i j ij a b nz eq
  exact ⟨u,v,nu,nv,mass.trans (Nat.mul_le_mul_left _ bound)⟩
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem avoid_sparse (ι : Type) [Fintype ι] (k K : ℕ)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → avoids A n L d →
      Table A S x z y s → K*S.card < n^2 := by
  obtain ⟨d,L,B,lp,bp,force⟩ := dense_ratio ι hk m K hK
  have cp : 0 < colCost B * 3 := by unfold colCost; positivity
  obtain ⟨M,small⟩ := Spatial.agreement_sparse k (colCost B * 3) hk cp
  refine ⟨d,L,M + colCost B * k + 1,lp,?_⟩
  intro I n A S x z y s hn an cap av o
  have h : 0 < n := by omega
  by_contra! dense
  obtain ⟨i,j,ij,T,ts,dt,f,_,eq⟩ := force h an cap av o dense
  obtain ⟨U,ut,du,g,gg⟩ :=
    paired_ratios (o.sub ts) h an cap (by omega) dt i j ij f eq
  obtain ⟨u,v,nu,nv,bound⟩ :=
    separate (o.sub (ut.trans ts)) h du i j ij f g (fun a ha => eq a (ut ha)) gg
  exact bound.not_gt (small n (by omega) A an cap u v (fun p _ => nu p) (fun p _ => nv p))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reciprocal_budget (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ n t : ℕ, δ*(n:ℝ)^2 ≤ t → n^2 ≤ K*t := by
  obtain ⟨K,hk⟩ := exists_nat_gt δ⁻¹
  have pos : 0 < (K:ℝ) := (inv_pos.mpr hd).trans hk
  have q : (1:ℝ) ≤ K*δ := by rw [← div_le_iff₀ hd,one_div]; exact hk.le
  refine ⟨K,by exact_mod_cast pos,?_⟩
  intro n t dt
  have e : (n : ℝ)^2 ≤ K*t := calc
    _ ≤ K*δ*(n:ℝ)^2 := le_mul_of_one_le_left (by positivity) q
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left dt pos.le
  exact_mod_cast e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Capture (A : Finset P) (n d : ℕ) (c : ℝ) : Prop :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c*n ≤ ((A.filter fun p => value F p = 0).card : ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem table_curve (ι : Type) [Fintype ι] (k : ℕ) (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      δ*(n : ℝ)^2 ≤ S.card → Capture A n d c := by
  obtain ⟨K,kp,lower⟩ := reciprocal_budget δ hd
  obtain ⟨d,L,N,lp,few⟩ := avoid_sparse ι k K hk kp m
  have pos : 0 < (L:ℝ) := by exact_mod_cast lp
  refine ⟨d,(L:ℝ)⁻¹,inv_pos.mpr pos,N,?_⟩
  intro I n A S x z y s hn an cap o mass
  have no : ¬ avoids A n L d := fun av => (few hn an cap av o).not_ge (lower _ _ mass)
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,sf,h⟩ := no
  exact ⟨F,nf,sf,(inv_mul_le_iff₀ pos).mpr (by exact_mod_cast h.le)⟩
end
end OrchardRoots.Motion
end
section
namespace OMA.R_Green69_green_69_R1_H2_R1
open Finset Green69
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ S ⊆ T, β * (A.card : ℝ)^2 ≤ S.card ∧
        ∃ (j : Fin 3) (f : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
          Set.InjOn f (↑S) ∧ (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
          ∀ i, ((S.image fun u => (p u i, p (f u) i)).card : ℝ) ≤ K * A.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∀ S ⊆ T, δ * (A.card : ℝ)^2 ≤ S.card →
      ∀ (j : Fin 3) (F : Finset (AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ))),
      m ≤ F.card →
      (∀ f ∈ F, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
        ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) →
      (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) →
      ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma select_witness {I X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (S : Finset I) (x d : I → X) (key : I → Y)
    (ha : A.Nonempty) (hd : ∀ u ∈ S, d u ∈ A)
    (hu : ∀ u ∈ S, ∀ v ∈ S, x u = x v → d u = d v → u = v)
    (hx : ∀ u ∈ S, ∀ v ∈ S, key u = key v → x u = x v) :
    ∃ U ⊆ S, S.card^2 ≤ (S.image key).card * (A.card * U.card) ∧
      ∀ u ∈ U, ∀ v ∈ U, x u = x v → key u = key v := by
  let fiber (y : Y) := S.filter (fun u => key u = y)
  let hits (a : X) := S.filter (fun u => a ∈ (fiber (key u)).image d)
  have hmaps : Set.MapsTo key (↑S) (↑(S.image key)) :=
    fun _ hu => mem_image_of_mem _ hu
  have hc (y : Y) : ((fiber y).image d).card = (fiber y).card := by
    apply card_image_of_injOn
    intro u h v h' e
    obtain ⟨us,ue⟩ := mem_filter.mp h
    obtain ⟨vs,ve⟩ := mem_filter.mp h'
    exact hu u us v vs (hx u us v vs (ue.trans ve.symm)) e
  have hh : ∑ a ∈ A, (hits a).card = ∑ y ∈ S.image key, (fiber y).card^2 := by
    calc
      _ = ∑ u ∈ S, (A.filter (fun a => a ∈ (fiber (key u)).image d)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun a u => a ∈ (fiber (key u)).image d)
      _ = ∑ u ∈ S, (fiber (key u)).card := by
        refine sum_congr rfl fun u _ => ?_
        have he : A.filter (fun a => a ∈ (fiber (key u)).image d) =
            (fiber (key u)).image d := by
          ext a
          rw [mem_filter, and_iff_right_iff_imp]
          intro h
          obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          exact hd v (mem_filter.mp hv).1
        rw [he,hc]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' (g := key) (fun i hi => mem_image_of_mem key hi)
          (fun y => (fiber y).card)]
        exact sum_congr rfl fun y _ => by rw [sum_const,smul_eq_mul,sq]
  obtain ⟨a,_,hmax⟩ := A.exists_max_image (fun a => (hits a).card) ha
  refine ⟨hits a,filter_subset ..,?_,?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (S.image key)
      (fun _ => (1 : ℕ)) (fun y => (fiber y).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    calc
      _ = (∑ y ∈ S.image key, (fiber y).card)^2 := congrArg (· ^ 2) (card_eq_sum_card_fiberwise hmaps)
      _ ≤ _ := cs
      _ ≤ _ := by
        rw [← hh]
        exact Nat.mul_le_mul_left _ ((sum_le_sum hmax).trans_eq (by rw [sum_const, smul_eq_mul]))
  · intro u h v h' e
    obtain ⟨us,hu'⟩ := mem_filter.mp h
    obtain ⟨vs,hv'⟩ := mem_filter.mp h'
    obtain ⟨w,hw,dw⟩ := mem_image.mp hu'
    obtain ⟨z,hz,dz⟩ := mem_image.mp hv'
    obtain ⟨ws,we⟩ := mem_filter.mp hw
    obtain ⟨zs,ze⟩ := mem_filter.mp hz
    have ewz := hu w ws z zs ((hx w ws u us we).trans
      (e.trans (hx z zs v vs ze).symm)) (dw.trans dz.symm)
    exact we.symm.trans ((congrArg key ewz).trans ze)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dense_witness {I X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (S : Finset I) (x d : I → X) (key : I → Y)
    (ha : A.Nonempty) (hd : ∀ u ∈ S, d u ∈ A)
    (hu : ∀ u ∈ S, ∀ v ∈ S, x u = x v → d u = d v → u = v)
    (hx : ∀ u ∈ S, ∀ v ∈ S, key u = key v → x u = x v)
    {β K : ℝ} (hb : 0 < β) (hk : 0 < K)
    (many : β * (A.card : ℝ)^2 ≤ S.card)
    (few : ((S.image key).card : ℝ) ≤ K * A.card) :
    ∃ U ⊆ S, β^2 / K * (A.card : ℝ)^2 ≤ U.card ∧
      ∀ u ∈ U, ∀ v ∈ U, x u = x v → key u = key v := by
  obtain ⟨U,us,hu',funct⟩ := select_witness A S x d key ha hd hu hx
  refine ⟨U,us,?_,funct⟩
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hmul : 0 < K * (A.card : ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hmul
  calc
    _ = (β * (A.card : ℝ)^2)^2 := by field_simp
    _ ≤ (S.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) many 2
    _ ≤ ((S.image key).card : ℝ) * (A.card * (U.card : ℝ)) := by exact_mod_cast hu'
    _ ≤ K * (A.card : ℝ) * (A.card * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right few (by positivity)
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma synchronize (J : Finset (Fin 3)) (β K : ℝ) (hb : 0 < β) (hk : 0 < K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {I X : Type} [DecidableEq X]
      (A : Finset X) (S : Finset I) (p q : I → Fin 3 → X),
      A.Nonempty → β * (A.card : ℝ)^2 ≤ S.card →
      (∀ u ∈ S, ∀ i, p u i ∈ A ∧ q u i ∈ A) →
      (∀ i, ∀ u ∈ S, ∀ v ∈ S, p u i = p v i → p u (i+1) = p v (i+1) → u = v) →
      (∀ i, ∀ u ∈ S, ∀ v ∈ S, q u i = q v i → q u (i+1) = q v (i+1) → u = v) →
      (∀ i, ((S.image fun u => (p u i, q u i)).card : ℝ) ≤ K * A.card) →
      ∃ U ⊆ S, γ * (A.card : ℝ)^2 ≤ U.card ∧
        ∀ i ∈ J, ∀ u ∈ U, ∀ v ∈ U, q u i = q v i ↔ p u i = p v i := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨β,hb,?_⟩
    intro I X _ A S p q _ h _ _ _ _
    exact ⟨S,Subset.rfl,h,by simp⟩
  | @insert i J _ ih =>
    obtain ⟨γ,hg,base⟩ := ih
    refine ⟨(γ^2/K)^2/K,by positivity,?_⟩
    intro I X _ A S p q ha h mem uniqP uniqQ few
    obtain ⟨R,rs,hr,prev⟩ := base A S p q ha h mem uniqP uniqQ few
    let key (u : I) := (p u i,q u i)
    have sparse (B : Finset I) (bs : B ⊆ S) :
        ((B.image key).card : ℝ) ≤ K * A.card :=
      (Nat.cast_le.mpr (card_le_card (image_mono key bs))).trans (few i)
    obtain ⟨V,vr,hv,fwd⟩ := dense_witness A R (fun u => p u i) (fun u => p u (i+1))
      key ha (fun u hu => (mem u (rs hu) _).1)
      (fun u hu v hv => uniqP i u (rs hu) v (rs hv))
      (fun _ _ _ _ e => (Prod.mk.inj e).1) hg hk hr (sparse R rs)
    have vs := vr.trans rs
    obtain ⟨U,uv,hu,bwd⟩ := dense_witness A V (fun u => q u i) (fun u => q u (i+1))
      key ha (fun u hu => (mem u (vs hu) _).2)
      (fun u hu v hv => uniqQ i u (vs hu) v (vs hv))
      (fun _ _ _ _ e => (Prod.mk.inj e).2) (by positivity) hk hv (sparse V vs)
    refine ⟨U,uv.trans vs,hu,?_⟩
    intro j hj u h₁ v h₂
    rcases mem_insert.mp hj with rfl | hJ
    · exact ⟨fun e => (Prod.mk.inj (bwd u h₁ v h₂ e)).1,
        fun e => (Prod.mk.inj (fwd u (uv h₁) v (uv h₂) e)).2⟩
    · exact prev j hJ u (vr (uv h₁)) v (vr (uv h₂))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma marked_pair_unique {T : Finset (AffineSubspace ℝ (ℝ × ℝ))}
    {A : Finset (ℝ × ℝ)} {p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ}
    (marks : ∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
      L = line[ℝ, p L 0, p L 1]) (i : Fin 3) :
    ∀ u ∈ T, ∀ v ∈ T, p u i = p v i → p u (i+1) = p v (i+1) → u = v := by
  have eqL (u) (hu : u ∈ T) : line[ℝ, p u i, p u (i+1)] = u := by
    obtain ⟨inj,mem,eq⟩ := marks u hu
    have h₁ := eq.le (mem i).2
    have h₂ := eq.le (mem (i+1)).2
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ h₂
      (inj.ne (show i ≠ i + 1 by fin_cases i <;> decide))).trans eq.symm
  intro u hu v hv h h'
  calc
    u = _ := (eqL u hu).symm
    _ = line[ℝ, p v i, p v (i+1)] := by rw [h,h']
    _ = _ := eqL v hv
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma one_partner (h : H1) (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ U ⊆ T, γ * (A.card : ℝ)^2 ≤ U.card ∧
        ∃ (j : Fin 3) (f : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
          (∀ u ∈ U, f u ∈ T ∧ f u ∉ U ∧ p (f u) j = p u j) ∧
          ∀ i, ∀ u ∈ U, ∀ v ∈ U, p (f u) i = p (f v) i ↔ p u i = p v i := by
  obtain ⟨β,K,hb,hK,N,matchings⟩ := h k hk δ hδ
  obtain ⟨γ,hg,sync⟩ := synchronize univ β K hb hK
  refine ⟨γ,hg,max N 1,?_⟩
  intro A T p hn cap many marks
  obtain ⟨S,st,large,j,f,inj,valid,few⟩ :=
    matchings A T p ((le_max_left ..).trans hn) cap many marks
  have ha : A.Nonempty := card_pos.mp ((le_max_right ..).trans hn)
  obtain ⟨U,us,hu,aligned⟩ := sync A S p (fun u => p (f u)) ha large
    (fun u h i => ⟨((marks u (st h)).2.1 i).1,((marks (f u) (valid u h).1).2.1 i).1⟩)
    (fun i u h v g => marked_pair_unique marks i u (st h) v (st g))
    (fun i u h v g a b => inj h g
      (marked_pair_unique marks i (f u) (valid u h).1 (f v) (valid v g).1 a b)) few
  refine ⟨U,us.trans st,hu,j,f,?_,fun i => aligned i (mem_univ _)⟩
  intro u h
  exact ⟨(valid u (us h)).1,fun h' => (valid u (us h)).2.1 (us h'),(valid u (us h)).2.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma many_partners (h : H1) (k : ℕ) (hk : 3 ≤ k) (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ S ⊆ T, γ * (A.card : ℝ)^2 ≤ S.card ∧
      ∃ F : Finset (AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
        F.card = r ∧
        (∀ f ∈ F, ∃ j, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
          ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) ∧
        (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) := by
  induction r generalizing δ with
  | zero =>
    refine ⟨δ,hδ,0,?_⟩
    intro A T p _ _ many _
    exact ⟨T,Subset.rfl,many,∅,rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨β,hb,N,first⟩ := one_partner h k hk δ hδ
    obtain ⟨γ,hg,M,more⟩ := ih β hb
    refine ⟨γ,hg,max (max N M) 1,?_⟩
    intro A T p hn cap many marks
    have hnm := (le_max_left ..).trans hn
    obtain ⟨B,bt,large,j,f,hf,ef⟩ := first A T p ((le_max_left ..).trans hnm) cap many marks
    obtain ⟨S,sb,hs,F,hF,valid,sep⟩ :=
      more A B p ((le_max_right ..).trans hnm) cap large (fun u hu => marks u (bt hu))
    have ha : 0 < (A.card : ℝ) := by
      exact_mod_cast (show 1 ≤ A.card from (le_max_right ..).trans hn)
    have pos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast pos)
    have inside (g) (hg' : g ∈ F) (v) (hv : v ∈ S) : g v ∈ B := by
      obtain ⟨_,good,_⟩ := valid g hg'
      exact (good v hv).1
    have new : f ∉ F := fun mem => (hf w (sb hw)).2.1 (inside f mem w hw)
    refine ⟨S,sb.trans bt,hs,insert f F,by rw [card_insert_of_notMem new,hF],?_,?_⟩
    · intro g hmem
      rcases mem_insert.mp hmem with rfl | hmem
      · exact ⟨j,fun u hu => ⟨(hf u (sb hu)).1,fun a => (hf u (sb hu)).2.1 (sb a),
          (hf u (sb hu)).2.2⟩,fun i u hu v hv => ef i u (sb hu) v (sb hv)⟩
      · obtain ⟨i,good,e⟩ := valid g hmem
        exact ⟨i,fun u hu => ⟨bt (good u hu).1,(good u hu).2⟩,e⟩
    · intro g hg' l hl u hu v hv e
      rcases mem_insert.mp hg' with rfl | hgg <;> rcases mem_insert.mp hl with rfl | hll
      · rfl
      · exact ((hf u (sb hu)).2.1 (e.symm ▸ inside l hll v hv)).elim
      · exact ((hf v (sb hv)).2.1 (e ▸ inside g hgg u hu)).elim
      · exact sep g hgg l hll u hu v hv e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma common_pivot {X Y : Type} (m : ℕ) (p : X → Fin 3 → Y) (T S : Finset X)
    (F : Finset (X → X)) (hF : F.card = 3 * m)
    (valid : ∀ f ∈ F, ∃ j, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
      ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) :
    ∃ j, ∃ G ⊆ F, m ≤ G.card ∧ ∀ f ∈ G,
      (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
      ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i := by
  choose! pivot good using valid
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := F) (t := univ) (f := pivot) (n := m)
    (fun _ _ => mem_univ _) univ_nonempty (by simp [hF])
  refine ⟨j,F.filter fun f => pivot f = j,filter_subset ..,hj,?_⟩
  intro f h
  obtain ⟨hf,rfl⟩ := mem_filter.mp h
  exact good f hf
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_line_bound (A : Finset (ℝ × ℝ)) (k : ℕ) (h : AtMostOnLine k A) :
    ∃ T : Finset (AffineSubspace ℝ (ℝ × ℝ)), tripleLines A = ↑T ∧
      numPairsWithThird A ≤ T.card * k^2 := by
  let E := (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧
    ∃ z ∈ A, z ≠ e.1 ∧ z ≠ e.2 ∧ z ∈ line[ℝ, e.1, e.2])
  let carrier := fun e : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, e.1, e.2]
  let T := E.image carrier
  have he : tripleLines A = ↑T := by
    ext L
    constructor
    · rintro ⟨x,hx,y,hy,z,hz,xy,zx,zy,col,rfl⟩
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,xy,z,hz,zx,zy,col⟩,rfl⟩
    · intro hl
      obtain ⟨⟨x,y⟩,ht,rfl⟩ := mem_image.mp (show L ∈ T from hl)
      obtain ⟨hxy,xy,z,hz,zx,zy,col⟩ := mem_filter.mp ht
      exact ⟨x,(mem_product.mp hxy).1,y,(mem_product.mp hxy).2,z,hz,xy,zx,zy,col,rfl⟩
  refine ⟨T,he,?_⟩
  have bound (L) (hl : L ∈ T) : (E.filter fun e => carrier e = L).card ≤ k^2 := by
    let P := A.filter (fun a => a ∈ L)
    have hp : P.card ≤ k := by
      apply h P (filter_subset ..)
      obtain ⟨x,_,y,_,_,_,_,_,_,_,eq⟩ := (show L ∈ tripleLines A by rw [he]; exact hl)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨x, y -ᵥ x, fun a ha => ?_⟩
      have ha' : a ∈ line[ℝ,x,y] := eq.le (mem_filter.mp ha).2
      rw [← vsub_vadd a x, vadd_left_mem_affineSpan_pair] at ha'
      obtain ⟨r,hr⟩ := ha'
      exact ⟨r, by rw [hr,vsub_vadd]⟩
    have hs : (E.filter fun e => carrier e = L) ⊆ P ×ˢ P := by
      intro e he'
      obtain ⟨hE,eq⟩ := mem_filter.mp he'
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hE).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,eq.le (left_mem_affineSpan_pair _ _ _)⟩,
        mem_filter.mpr ⟨hy,eq.le (right_mem_affineSpan_pair _ _ _)⟩⟩
    calc
      _ ≤ (P ×ˢ P).card := card_le_card hs
      _ = P.card^2 := by rw [card_product,sq]
      _ ≤ k^2 := Nat.pow_le_pow_left hp 2
  have hm : Set.MapsTo carrier (↑E) (↑T) := fun _ hu => mem_image_of_mem _ hu
  calc
    numPairsWithThird A = E.card := by unfold numPairsWithThird E; congr 1
    _ = _ := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ T, k^2 := sum_le_sum bound
    _ = _ := by rw [sum_const, smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mark_lines (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
    (he : tripleLines A = ↑T) :
    ∃ p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ,
      ∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1] := by
  have hex (L) (h : L ∈ T) :
      ∃ q : Fin 3 → ℝ × ℝ, Function.Injective q ∧ (∀ i, q i ∈ A ∧ q i ∈ L) ∧
        L = line[ℝ,q 0,q 1] := by
    obtain ⟨x,hx,y,hy,z,hz,xy,zx,zy,col,rfl⟩ := (show L ∈ tripleLines A by rw [he]; exact h)
    refine ⟨![x,y,z],?_,?_,rfl⟩
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [xy,Ne.symm xy,zx,Ne.symm zx,zy,Ne.symm zy]
    · intro i
      fin_cases i
      · exact ⟨hx,left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hy,right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hz,col⟩
  choose! p good using hex
  exact ⟨p,good⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_set (A : Finset (ℝ × ℝ)) (N : ℕ) (hn : A.card < N)
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1 / ((N : ℝ)+1)) :
    ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B := by
  by_cases h : A = ∅
  · exact ⟨∅,empty_subset _,by simp [h],MvPolynomial.X 0,MvPolynomial.X_ne_zero 0,
      (MvPolynomial.totalDegree_X 0).le.trans (by decide),by simp⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  refine ⟨{x},singleton_subset_iff.mpr hx,?_,MvPolynomial.X 0 - MvPolynomial.C x.1,?_,?_,?_⟩
  · have ha : (A.card : ℝ) ≤ N + (1 : ℝ) := by exact_mod_cast (show A.card ≤ N + 1 by omega)
    rw [card_singleton,Nat.cast_one]
    calc
      _ ≤ c * ((N : ℝ)+1) := mul_le_mul_of_nonneg_left ha hc.le
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < (N : ℝ)+1)).mp hc'
  · intro e
    have he := congrArg (MvPolynomial.eval ![x.1 + 1,x.2]) e
    simp at he
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_X 0).le.trans (by decide)) (by simp))
  · intro a hm
    rw [mem_singleton.mp hm]
    simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Green69_green_69_R1.H2 := by
  intro pair cubic k hk δ hδ
  have pk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨m,_,conclude⟩ := cubic k hk
  obtain ⟨γ,hg,N,amplify⟩ := many_partners pair k hk (3*m) (δ / (k : ℝ)^2) (by positivity)
  obtain ⟨c,hc,M,finish⟩ := conclude γ hg
  let d := min c (1 / ((max N M : ℕ) + (1 : ℝ)))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro A cap many
  by_cases hn : max N M ≤ A.card
  · obtain ⟨T,he,ht⟩ := rich_line_bound A k cap
    obtain ⟨p,marks⟩ := mark_lines A T he
    have dense : δ / (k : ℝ)^2 * (A.card : ℝ)^2 ≤ T.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (k : ℝ)^2)]
      exact many.trans (by exact_mod_cast ht)
    obtain ⟨S,st,hs,F,hF,aligned,sep⟩ :=
      amplify A T p ((le_max_left ..).trans hn) cap dense marks
    obtain ⟨j,G,gf,hG,good⟩ := common_pivot m p T S F hF aligned
    obtain ⟨B,ba,big,onCurve⟩ :=
      finish A T p ((le_max_right ..).trans hn) cap marks S st hs j G hG good
        (fun f hf g h => sep f (gf hf) g (gf h))
    exact ⟨B,ba,(mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans big,onCurve⟩
  · exact small_set A (max N M) (lt_of_not_ge hn) d hd (min_le_right ..)
end OMA.R_Green69_green_69_R1_H2_R1
end
section
namespace OrchardRoots.Motion
open Finset Green69 OMA.R_Green69_green_69_R1_H2_R1
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Line := AffineSubspace ℝ P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Marks := Line → Fin 3 → P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Marked (A : Finset P) (T : Finset Line) (p : Marks) :=
  ∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
    L = line[ℝ, p L 0, p L 1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma capped_of_green {A : Finset P} {k : ℕ} (cap : AtMostOnLine k A) : Capped A k := by
  intro T sub p v col
  apply cap T sub
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,v,fun x hx => ?_⟩
  obtain ⟨t,h⟩ := col x hx
  exact ⟨t,by rw [h]; change p+t • v = t • v + p; abel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma affine_mem (p q : P) (t : ℝ) : p + t • (q-p) ∈ line[ℝ,p,q] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,?_⟩
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
  abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coefficient {x z y : P} (hx : x ≠ y) (hz : z ≠ y) (h : y ∈ line[ℝ,z,x]) :
    ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧
      x-y = (1-s) • (x-z) ∧ z-y = (-s) • (x-z) := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at hx hz ⊢
  refine ⟨t,?_,?_,by module,by module⟩
  · rintro rfl
    exact hz (by module)
  intro e
  rw [← sub_eq_zero.mp e] at hx
  exact hx (by module)
variable {A : Finset P} {T S : Finset Line} {p : Marks} {j : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Marked.through (marks : Marked A T p) {L : Line} (h : L ∈ T)
    {x y : P} (a : x ∈ L) (b : y ∈ L) (ne : x ≠ y) :
    line[ℝ,x,y] = L := by
  have e := (marks L h).2.2
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (e.le a) (e.le b) ne).trans e.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Marked.fan (marks : Marked A T p) {L R : Line} (hl : L ∈ T) (hr : R ∈ T) (ne : L ≠ R)
    {x z y : P} (xl : x ∈ L) (yl : y ∈ L) (zr : z ∈ R) (yr : y ∈ R)
    (nx : y ≠ x) (nz : y ≠ z) : wedge (x-y) (z-y) ≠ 0 := by
  intro zero
  have det : wedge (y-z) (x-z) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at zero ⊢
    linear_combination zero
  obtain ⟨t,h⟩ := det_line nx det
  have zl : z ∈ L := by
    rw [← marks.through hl yl xl nx,h]
    exact affine_mem y x t
  exact ne ((marks.through hl yl zl nz).symm.trans (marks.through hr yr zr nz))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def parallelLists (T S : Finset Line) (p : Marks) (j : Fin 3) (f : Line → Line) :=
  (∀ a ∈ S, f a ∈ T ∧ p (f a) j = p a j) ∧
  ∀ i, ∀ a ∈ S, ∀ b ∈ S, p (f a) i = p (f b) i ↔ p a i = p b i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma joins_to_table {ι : Type} (slot : ι) (marks : Marked A T p) (st : S ⊆ T)
    (f : ι → Line → Line) (valid : ∀ i, parallelLists T S p j (f i))
    (apart : ∀ a ∈ S, Function.Injective (fun i => f i a)) :
    ∃ (x z : Line → ι → P) (y : Line → P) (s : Line → ι → ℝ), Table A S x z y s := by
  let x := fun a i => p (f i a) (j+1)
  let z := fun a i => p (f i a) (j+1+1)
  let y := fun a => p a j
  have jay : j ≠ j+1 := by fin_cases j <;> decide
  have jay' : j ≠ j+1+1 := by fin_cases j <;> decide
  have diff : j+1+1 ≠ j+1 := by fin_cases j <;> decide
  have data (a : Line) (ha : a ∈ S) (i : ι) :
      f i a ∈ T ∧ x a i ∈ A ∧ z a i ∈ A ∧ x a i ∈ f i a ∧ z a i ∈ f i a ∧
        y a ∈ f i a ∧ y a ≠ x a i ∧ y a ≠ z a i ∧ z a i ≠ x a i := by
    obtain ⟨h,e⟩ := (valid i).1 a ha
    obtain ⟨inj,mem,_⟩ := marks _ h
    unfold y
    rw [← e]
    exact ⟨h,(mem _).1,(mem _).1,(mem _).2,(mem _).2,(mem _).2,
      inj.ne jay,inj.ne jay',inj.ne diff⟩
  have coef (a : Line) (ha : a ∈ S) (i : ι) :
      ∃ t : ℝ, t ≠ 0 ∧ 1-t ≠ 0 ∧ x a i-y a = (1-t) • (x a i-z a i) ∧
        z a i-y a = (-t) • (x a i-z a i) := by
    obtain ⟨h,_,_,xl,zl,yl,nx,nz,n⟩ := data a ha i
    exact coefficient nx.symm nz.symm (by rw [marks.through h zl xl n]; exact yl)
  choose! s hs using coef
  refine ⟨x,z,y,s,fun a ha i => (data a ha i).2.1,fun a ha i => (data a ha i).2.2.1,
    fun a ha => ((marks a (st ha)).2.1 j).1,?_,?_,?_,?_,?_⟩
  · intro a ha
    refine ⟨fun i => (hs a ha i).2.2,fun i => (hs a ha i).1,fun i => (hs a ha i).2.1,?_⟩
    intro i l il
    obtain ⟨hi,_,_,xi,_,yi,ni,_⟩ := data a ha i
    obtain ⟨hl,_,_,xl,_,yl,nl,_⟩ := data a ha l
    exact marks.fan hi hl ((apart a ha).ne il) xi yi xl yl ni nl
  · intro a ha b hb i e
    exact funext fun l => ((valid l).2 _ a ha b hb).mpr (((valid i).2 _ a ha b hb).mp e)
  · intro a ha b hb i e
    exact funext fun l => ((valid l).2 _ a ha b hb).mpr (((valid i).2 _ a ha b hb).mp e)
  · intro a ha b hb ex ez
    exact marked_pair_unique marks (j+1) a (st ha) b (st hb)
      (((valid slot).2 _ a ha b hb).mp (congrFun ex slot))
      (((valid slot).2 _ a ha b hb).mp (congrFun ez slot))
  intro a ha b hb ex ey
  exact marked_pair_unique marks j a (st ha) b (st hb) ey
    (((valid slot).2 _ a ha b hb).mp (congrFun ex slot))
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion OMA.R_Green69_green_69_R1_H2_R1
variable {A : Finset P} {T S : Finset Line} {p : Marks} {j : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma marked_table {ι : Type} (slot : ι) (marks : Marked A T p) (st : S ⊆ T)
    (f : ι → Line → Line) (valid : ∀ i, parallelLists T S p j (f i))
    (apart : ∀ a ∈ S, Function.Injective (fun i => f i a)) :
    ∃ (s : Line → ι → ℝ), Table A S (fun a i => p (f i a) (j+1))
      (fun a i => p (f i a) (j+1+1)) (fun a => p a j) s := by
  let x := fun a i => p (f i a) (j+1)
  let z := fun a i => p (f i a) (j+1+1)
  let y := fun a => p a j
  have jay : j ≠ j+1 := by fin_cases j <;> decide
  have jay' : j ≠ j+1+1 := by fin_cases j <;> decide
  have diff : j+1+1 ≠ j+1 := by fin_cases j <;> decide
  have data (a : Line) (ha : a ∈ S) (i : ι) :
      f i a ∈ T ∧ x a i ∈ A ∧ z a i ∈ A ∧ x a i ∈ f i a ∧ z a i ∈ f i a ∧
        y a ∈ f i a ∧ y a ≠ x a i ∧ y a ≠ z a i ∧ z a i ≠ x a i := by
    obtain ⟨h,e⟩ := (valid i).1 a ha
    obtain ⟨inj,mem,_⟩ := marks _ h
    unfold y
    rw [← e]
    exact ⟨h,(mem _).1,(mem _).1,(mem _).2,(mem _).2,(mem _).2,
      inj.ne jay,inj.ne jay',inj.ne diff⟩
  have coef (a : Line) (ha : a ∈ S) (i : ι) :
      ∃ t : ℝ, t ≠ 0 ∧ 1-t ≠ 0 ∧ x a i-y a = (1-t) • (x a i-z a i) ∧
        z a i-y a = (-t) • (x a i-z a i) := by
    obtain ⟨h,_,_,xl,zl,yl,nx,nz,n⟩ := data a ha i
    exact coefficient nx.symm nz.symm (by rw [marks.through h zl xl n]; exact yl)
  choose! s hs using coef
  refine ⟨s,fun a ha i => (data a ha i).2.1,fun a ha i => (data a ha i).2.2.1,
    fun a ha => ((marks a (st ha)).2.1 j).1,?_,?_,?_,?_,?_⟩
  · intro a ha
    refine ⟨fun i => (hs a ha i).2.2,fun i => (hs a ha i).1,fun i => (hs a ha i).2.1,?_⟩
    intro i l il
    obtain ⟨hi,_,_,xi,_,yi,ni,_⟩ := data a ha i
    obtain ⟨hl,_,_,xl,_,yl,nl,_⟩ := data a ha l
    exact marks.fan hi hl ((apart a ha).ne il) xi yi xl yl ni nl
  · intro a ha b hb i e
    exact funext fun l => ((valid l).2 _ a ha b hb).mpr (((valid i).2 _ a ha b hb).mp e)
  · intro a ha b hb i e
    exact funext fun l => ((valid l).2 _ a ha b hb).mpr (((valid i).2 _ a ha b hb).mp e)
  · intro a ha b hb ex ez
    exact marked_pair_unique marks (j+1) a (st ha) b (st hb)
      (((valid slot).2 _ a ha b hb).mp (congrFun ex slot))
      (((valid slot).2 _ a ha b hb).mp (congrFun ez slot))
  intro a ha b hb ex ey
  exact marked_pair_unique marks j a (st ha) b (st hb) ey
    (((valid slot).2 _ a ha b hb).mp (congrFun ex slot))
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pt := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coord (h : ℝ) (p : Pt) := p.1 + h*p.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def val (h t : ℝ) (p : Pt) := p.2 + t*coord h p
variable {A : Finset Pt} {m k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shear (A : Finset Pt) : ∃ h, Set.InjOn (coord h) (↑A) := by
  let bad (x : Pt × Pt) := (x.2.1-x.1.1)/(x.1.2-x.2.2)
  obtain ⟨h,nh⟩ := Infinite.exists_notMem_finset ((A ×ˢ A).image bad)
  refine ⟨h,?_⟩
  intro p hp q hq eq
  unfold coord at eq
  by_cases b : p.2 = q.2
  · rw [b] at eq
    exact Prod.ext (add_right_cancel eq) b
  exfalso
  apply nh
  refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr b)).mpr (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fiber_cap (cap : Green69.AtMostOnLine k A) (h : ℝ) (t : ℕ → ℝ) :
    Limited A (fun i => val h (t i)) k := by
  intro i z
  apply cap _ (filter_subset ..)
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    ⟨(-h*z,z),(1+h*t i,-t i),?_⟩
  intro p hp
  have e := (mem_filter.mp hp).2
  refine ⟨coord h p,?_⟩
  rw [vadd_eq_add,← e]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,val,coord]
    <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma on_join {h : ℝ} (inj : Set.InjOn (coord h) (↑A)) {p q : Pt}
    (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) :
    ∃ t, ∀ x ∈ line[ℝ,p,q], val h t x = val h t p := by
  have c : coord h q - coord h p ≠ 0 :=
    sub_ne_zero.mpr fun e => ne (inj hp hq e.symm)
  let t := (p.2-q.2)/(coord h q-coord h p)
  have d : t*(coord h q-coord h p) = p.2-q.2 := div_mul_cancel₀ _ c
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,val,coord,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  unfold coord at d
  linear_combination s*d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma timeline (T : Finset ℝ) :
    ∃ t : ℕ → ℝ, Monotone t ∧ ∀ x ∈ T, ∃ i ≤ T.card, t i = x := by
  by_cases e : T.card = 0
  · exact ⟨fun _ => 0,monotone_const,by simp [card_eq_zero.mp e]⟩
  let b := T.orderIsoOfFin rfl
  let idx (n : ℕ) : Fin T.card := ⟨min n (T.card-1),by omega⟩
  refine ⟨fun i => (b (idx i)).val,?_,?_⟩
  · intro i j l
    exact b.monotone (show idx i ≤ idx j from min_le_min_right _ l)
  intro x hx
  obtain ⟨i,hi⟩ := b.surjective ⟨x,hx⟩
  have g : idx i.val = i := by
    apply Fin.ext
    simp only [idx]
    omega
  exact ⟨i.val,i.isLt.le,by dsimp only; rw [g,hi]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem plane {I : Type} {S : Finset I} {H : I → Finset Pt} (cap : Green69.AtMostOnLine k A)
    (mp : 0 < m) (ma : m ≤ A.card)
    (g : ∀ a ∈ S, H a ⊆ A ∧ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ z ∈ H a, z ∈ line[ℝ,p,q]) :
    Nonempty (Cover A S H k m) := by
  obtain ⟨h,inj⟩ := shear A
  have chooseTime (a : I) (ha : a ∈ S) : ∃ t p, ∀ z ∈ H a, val h t z = val h t p := by
    obtain ⟨_,p,hp,q,hq,l,r⟩ := g a ha
    obtain ⟨t,w⟩ := on_join inj hp hq l
    exact ⟨t,p,fun z hz => w z (r z hz)⟩
  choose! v p straight using chooseTime
  obtain ⟨t,inc,all⟩ := timeline (S.image v)
  apply together (n := (S.image v).card) (fiber_cap cap h t)
    (linear_once Prod.snd (coord h) inc) mp ma
  intro a ha
  obtain ⟨i,l,e⟩ := all _ (mem_image_of_mem v ha)
  refine ⟨(g a ha).1,i,l,p a,?_⟩
  rw [e]
  exact straight a ha
end
end OrchardRoots.Sweep
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def paint (p : Marks) (g : P → ℕ) (l : Line) := g (p l 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def begun (T : Finset Line) (p : Marks) (v : Line → ℝ) (g : P → ℕ) (q : P) (u : ℝ) :=
  (T.filter fun j => q ∈ j ∧ v j ≤ u).image (paint p g)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def live (T : Finset Line) (p : Marks) (v : Line → ℝ) (g : P → ℕ) (q : P) (u : ℝ) :=
  (begun T p v g q u).filter fun a => ∃ j ∈ T, q ∈ j ∧ u ≤ v j ∧ paint p g j = a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Depth (A : Finset P) (T : Finset Line) (p : Marks) (v : Line → ℝ) (g : P → ℕ) (H : ℕ) :=
  ∀ q ∈ A, ∀ u, (live T p v g q u).card ≤ H
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Dates (T : Finset Line) (h : ℝ) (v : Line → ℝ) :=
  ∀ l ∈ T, ∀ x ∈ l, ∀ y ∈ l, val h (v l) x = val h (v l) y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dates (o : Marked A T p) (inj : Set.InjOn (coord h) (↑A)) :
    ∃ v, Dates T h v := by
  have e (l) (a : l ∈ T) :
      ∃ t : ℝ, ∀ x ∈ l, ∀ y ∈ l, val h t x = val h t y := by
    obtain ⟨s,r,g⟩ := o l a
    obtain ⟨t,w⟩ := on_join inj (r 0).1 (r 1).1 (s.ne (by decide : (0:Fin 3) ≠ 1))
    exact ⟨t,fun x hx y hy => (w _ (g ▸ hx)).trans (w _ (g ▸ hy)).symm⟩
  choose! v good using e
  exact ⟨v,good⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma begun_mono (T : Finset Line) (p : Marks) (v : Line → ℝ) (g : P → ℕ) (q : P) :
    Monotone (begun T p v g q) := by
  intro s t st
  apply image_mono
  intro i w
  obtain ⟨a,b,c⟩ := mem_filter.mp w
  exact mem_filter.mpr ⟨a,b,c.trans st⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma begun_sub (o : Marked A T p) (v : Line → ℝ) (g : P → ℕ) (q : P) (u : ℝ) :
    begun T p v g q u ⊆ A.image g := by
  intro a ha
  obtain ⟨l,b,rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem g ((o _ (mem_filter.mp b).1).2.1 0).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_live : a ∈ live T p v g q u ↔
    (∃ l ∈ T, q ∈ l ∧ v l ≤ u ∧ paint p g l = a) ∧
      ∃ j ∈ T, q ∈ j ∧ u ≤ v j ∧ paint p g j = a := by
  simp only [live,begun,mem_filter,mem_image,and_assoc]
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {z : P → ℕ → ℕ} {m n k i j : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Meter (A : Finset P) (z : P → ℕ → ℕ) := ∀ p ∈ A, Monotone (z p) ∧ ∀ i, z p i ≤ A.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def progress (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (p : P) (i : ℕ) :=
  z p i + cost (fun a => rank A f a p) i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def period (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m : ℕ) (p : P) (i : ℕ) :=
  progress A f z p i / m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma variation (g : ℕ → ℕ) (l : i ≤ j) :
    cost g i + Nat.dist (g i) (g j) ≤ cost g j := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [show cost g (j+1) = cost g j + Nat.dist (g j) (g (j+1)) from sum_range_succ ..]
    unfold Nat.dist at *
    omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma advance {p : P} (ok : Meter A z) (hp : p ∈ A) (l : i ≤ j) :
    progress A f z p i + (z p j-z p i) + Nat.dist (rank A f i p) (rank A f j p)
      ≤ progress A f z p j := by
  have a := variation (fun a => rank A f a p) l
  have b := (ok p hp).1 l
  unfold progress
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma period_mono {p : P} (ok : Meter A z) (hp : p ∈ A) :
    Monotone (period A f z m p) := by
  intro i j l
  exact Nat.div_le_div_right (by have := advance (f := f) ok hp l;omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma period_le {p : P} (ok : Meter A z) (hp : p ∈ A) (s : Once f) :
    period A f z m p i ≤ 2*A.card/m := by
  unfold period progress
  exact Nat.div_le_div_right ((Nat.add_le_add ((ok p hp).2 i) (rank_cost s A p i)).trans_eq
    (two_mul _).symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_distance (mp : 0 < m) {a b : ℕ} (e : a/m = b/m) : b < a+m := by
  have x := Nat.lt_mul_div_succ b mp
  rw [←e,mul_add,mul_one] at x
  exact x.trans_le (Nat.add_le_add_right (Nat.mul_div_le ..) _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma same_period {p : P} (ok : Meter A z) (hp : p ∈ A) (mp : 0 < m)
    (l : i ≤ j) (e : period A f z m p i = period A f z m p j) :
    z p j < z p i + m ∧ Nat.dist (rank A f i p) (rank A f j p) < m := by
  have h := advance (f := f) ok hp l
  unfold period at e
  have g := small_distance mp e
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma consecutive_bands {p : P} (ok : Meter A z) (hp : p ∈ A) (mp : 0 < m)
    (e : period A f z m p i = period A f z m p j) :
    rank A f i p / m ≤ rank A f j p / m + 1 := by
  have low : Nat.dist (rank A f i p) (rank A f j p) < m := by
    rcases le_total i j with l|l
    · exact (same_period ok hp mp l e).2
    rw [Nat.dist_comm]
    exact (same_period ok hp mp l e.symm).2
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul mp,mul_comm _ m,Nat.mul_succ]
  have h := Nat.lt_mul_div_succ (rank A f j p) mp
  unfold Nat.dist at low
  omega
end
end OrchardRoots.History
end
section
namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section
variable {H : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def firstIn (X : Finset (H × ℕ × ℕ)) (u : H × ℕ × ℕ) :=
  ∀ b, (u.1,u.2.1,b) ∈ X → u.2.2 ≤ b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chain_count (X : Finset (H × ℕ × ℕ)) (Y Z : Finset (H × ℕ))
    (a : ∀ h s t, (h,s,t) ∈ X → (h,s) ∈ Y)
    (b : ∀ h s t, (h,s,t) ∈ X → (h,t) ∈ Z)
    (ord : ∀ h s t u v, (h,s,t) ∈ X → (h,u,v) ∈ X → s < u → t ≤ v) :
    X.card ≤ Y.card + Z.card := by
  rw [←card_filter_add_card_filter_not (s := X) (firstIn X)]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn (fun x => (x.1,x.2.1)) ?_ ?_
    · rintro ⟨h,s,t⟩ e
      exact a h s t (mem_filter.mp e).1
    rintro ⟨h,s,t⟩ x ⟨k,u,v⟩ y e
    change (h,s) = (k,u) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨m,f⟩ := mem_filter.mp x
    obtain ⟨n,g⟩ := mem_filter.mp y
    rw [show t = v from le_antisymm (f v n) (g t m)]
  refine card_le_card_of_injOn (fun x => (x.1,x.2.2)) ?_ ?_
  · rintro ⟨h,s,t⟩ e
    exact b h s t (mem_filter.mp e).1
  rintro ⟨h,s,t⟩ x ⟨k,u,v⟩ y e
  change (h,t) = (k,v) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨m,f⟩ := mem_filter.mp x
  obtain ⟨n,g⟩ := mem_filter.mp y
  rcases lt_trichotomy s u with d|d|d
  · exact (g (fun v hv => ord h s t u v m hv d)).elim
  · rw [d]
  exact (f (fun v hv => ord h u t s v n hv d)).elim
end
end OrchardRoots.History
end
section
namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {z : P → ℕ → ℕ} {m n k i j : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Key (P : Type) := (P × ℕ) × ℕ × ℕ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stamp (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m : ℕ) (p : P) (i : ℕ) :
    Key P := ((p,(box A f m i p).1),(box A f m i p).2,period A f z m p i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stamps (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m n : ℕ) :=
  A.biUnion fun p => (range (n+1)).image (stamp A f z m p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma in_stamps {p : P} (hp : p ∈ A) (le : i ≤ n) :
    stamp A f z m p i ∈ stamps A f z m n :=
  mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr le),rfl⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma unstamp {p : P} {b t s : ℕ} (h : ((p,b),t,s) ∈ stamps A f z m n) :
    p ∈ A ∧ ∃ i ≤ n, box A f m i p = (b,t) ∧ period A f z m p i = s := by
  obtain ⟨q,hq,e⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,eq⟩ := mem_image.mp e
  rcases Prod.mk.inj eq with ⟨a,c⟩
  rcases Prod.mk.inj a with ⟨rfl,d⟩
  rcases Prod.mk.inj c with ⟨f',g⟩
  exact ⟨hq,i,Nat.lt_succ_iff.mp (mem_range.mp hi),Prod.ext d f',g⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def arrivals (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) : Finset ((P × ℕ) × ℕ) :=
  (boxes A f m n).biUnion fun b => (pool A f m n b).image fun p => ((p,b.1),b.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bands (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m n : ℕ) (p : P) (s : ℕ) :=
  ((range (n+1)).filter fun i => period A f z m p i = s).image
    fun i => rank A f i p / m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def locations (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m n : ℕ) :
    Finset ((P × ℕ) × ℕ) :=
  A.biUnion fun p => (range (2*A.card/m+1)).biUnion fun s =>
    (bands A f z m n p s).image fun b => ((p,b),s)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_clocks (ok : Meter A z) (s : Once f) (m n : ℕ) :
    (stamps A f z m n).card ≤ (arrivals A f m n).card + (locations A f z m n).card := by
  apply chain_count
  · rintro ⟨p,b⟩ t d h
    obtain ⟨hp,i,le,e,_⟩ := unstamp h
    exact mem_biUnion.mpr ⟨(b,t),e ▸ used le,
      mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,i,le,e⟩,rfl⟩⟩
  · rintro ⟨p,b⟩ t d h
    obtain ⟨hp,i,le,e,rfl⟩ := unstamp h
    refine mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
      ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr (period_le ok hp s)),mem_image.mpr ⟨b,?_,rfl⟩⟩⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr le),rfl⟩,
      congrArg Prod.fst e⟩
  rintro ⟨p,b⟩ t d u v h g lt
  obtain ⟨hp,i,_,a,rfl⟩ := unstamp h
  obtain ⟨_,j,_,c,rfl⟩ := unstamp g
  have tag_eq (x w : ℕ) (e : box A f m x p = (b,w)) : tag A f m b x = w := by
    have t := congrArg Prod.snd e
    change tag A f m (rank A f x p / m) x = w at t
    have q : rank A f x p / m = b := congrArg Prod.fst e
    rwa [q] at t
  apply period_mono ok hp
  by_contra! d
  have e : tag A f m b j ≤ tag A f m b i := Nat.div_le_div_right ((clock_mono A f m b) d.le)
  rw [tag_eq _ _ c,tag_eq _ _ a] at e
  exact lt.not_ge e
end
end OrchardRoots.History
end
section
namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {z : P → ℕ → ℕ} {m n k i j : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma arrivals_le (cap : Limited A f k) (mp : 0 < m) (ma : m ≤ A.card)
    (s : Once f) (n : ℕ) :
    (arrivals A f m n).card*m ≤ 5*(3*k+1)*A.card^2 := by
  have t : (arrivals A f m n).card ≤ (boxes A f m n).card*((3*k+1)*m) := by
    refine card_biUnion_le.trans ((sum_le_sum
      (fun b _ => card_image_le.trans (pool_le cap mp n b))).trans ?_)
    rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ t).trans ?_
  calc
    _ = (3*k+1)*((boxes A f m n).card*m^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (boxes_le mp ma s n)).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bands_le {p : P} (hp : p ∈ A) (ok : Meter A z) (mp : 0 < m) (n s : ℕ) :
    (bands A f z m n p s).card ≤ 3 := by
  rcases (bands A f z m n p s).eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  let a := rank A f i p / m
  have cover : bands A f z m n p s ⊆ Ico (a-1) (a+2) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have u := consecutive_bands ok hp mp eq
    have v := consecutive_bands ok hp mp eq.symm
    rw [mem_Ico]
    exact ⟨Nat.sub_le_iff_le_add.mpr u,Nat.lt_succ_of_le v⟩
  exact (card_le_card cover).trans (by rw [Nat.card_Ico];omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma locations_le (ok : Meter A z) (mp : 0 < m) (ma : m ≤ A.card) (n : ℕ) :
    (locations A f z m n).card*m ≤ 9*A.card^2 := by
  let e := 2*A.card/m+1
  have t : (locations A f z m n).card ≤ A.card*(e*3) := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => e*3) (fun p hp =>
      card_biUnion_le.trans ((sum_le_sum (fun s _ =>
        card_image_le.trans (bands_le hp ok mp n s))).trans ?_))).trans ?_)
    · rw [sum_const,smul_eq_mul,card_range]
    rw [sum_const,smul_eq_mul]
  have a : m*e ≤ 3*A.card := by
    unfold e
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (2*A.card) m
    omega
  refine (Nat.mul_le_mul_right _ t).trans ?_
  calc
    _ = A.card * 3 * (m * e) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ a).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stamp_count (cap : Limited A f k) (mp : 0 < m) (ma : m ≤ A.card)
    (s : Once f) (ok : Meter A z) (n : ℕ) :
    (stamps A f z m n).card*m ≤ (5*(3*k+1)+9)*A.card^2 := by
  refine (Nat.mul_le_mul_right _ (two_clocks ok s m n)).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add (arrivals_le cap mp ma s n) (locations_le ok mp ma n)
end
end OrchardRoots.History
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.History
variable {t : ℕ → ℝ} {i i' : ℕ} {f : ℕ → P → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def starts (T : Finset Line) (p : Marks) (v : Line → ℝ) (g : P → ℕ) (m : ℕ)
    (t : ℕ → ℝ) (q : P) (i : ℕ) := m*(begun T p v g q (t i)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma meter (o : Marked A T p) (cost : m*(A.image g).card ≤ A.card)
    (v : Line → ℝ) (mt : Monotone t) : Meter A (starts T p v g m t) := by
  intro q _
  exact ⟨fun _ _ le => Nat.mul_le_mul_left _
    (card_le_card (begun_mono _ _ _ _ _ (mt le))), fun i =>
    (Nat.mul_le_mul_left _ (card_le_card (begun_sub o v g q (t i)))).trans cost⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma unchanged (o : Marked A T p) (cost : m*(A.image g).card ≤ A.card)
    (mp : 0 < m) (mt : Monotone t) (mem : q ∈ A) (le : i ≤ i')
    (e : period A f (starts T p v g m t) m q i = period A f (starts T p v g m t) m q i') :
    begun T p v g q (t i) = begun T p v g q (t i') := by
  have a := (same_period (meter o cost v mt) mem mp le e).1
  apply eq_of_subset_of_card_le (begun_mono _ _ _ _ _ (mt le))
  by_contra! bad
  have b := Nat.mul_le_mul_left m (Nat.succ_le_of_lt bad)
  rw [Nat.mul_succ] at b
  exact a.not_ge b
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.History
variable {t : ℕ → ℝ} {i i' : ℕ} {f : ℕ → P → ℝ}
variable {s : Key P} {z : P → ℕ → ℕ} {δ : Line → ℕ} {w : Line → Box × ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def first (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m : ℕ) (s : Key P) :=
  Nat.find (p := fun i => stamp A f z m s.1.1 i = s ∨ ¬ ∃ j, stamp A f z m s.1.1 j = s)
    (by
      by_cases a : ∃ j, stamp A f z m s.1.1 j = s
      · obtain ⟨j,e⟩ := a
        exact ⟨j,Or.inl e⟩
      exact ⟨0,Or.inr a⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma first_ok (eq : stamp A f z m q i = s) :
    first A f z m s ≤ i ∧ stamp A f z m q (first A f z m s) = s := by
  subst s
  unfold first
  refine ⟨Nat.find_min' _ (Or.inl rfl),?_⟩
  let a := stamp A f z m q
  have has : ∃ j, a j = a i ∨ ¬ ∃ b, a b = a i := ⟨i,Or.inl rfl⟩
  exact (Nat.find_spec has).resolve_right fun no => no ⟨i,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def options (A : Finset P) (T : Finset Line) (p : Marks) (v : Line → ℝ) (g : P → ℕ)
    (m : ℕ) (t : ℕ → ℝ) (f : ℕ → P → ℝ) (s : Key P) :=
  live T p v g s.1.1 (t (first A f (starts T p v g m t) m s))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pay (o : Marked A T p) (cost : m*(A.image g).card ≤ A.card)
    (mp : 0 < m) (mt : Monotone t) (mem : q ∈ A) (r : l ∈ T) (j : q ∈ l)
    (time : t i = v l) (e : stamp A f (starts T p v g m t) m q i = s) :
    paint p g l ∈ options A T p v g m t f s := by
  obtain ⟨le,at0⟩ := first_ok e
  have key : s.1.1 = q := congrArg (fun a : Key P => a.1.1) e.symm
  have eq := unchanged (f := f) o cost mp mt mem le
    (congrArg (fun a : Key P => a.2.2) (at0.trans e.symm))
  unfold options
  rw [key,live,eq]
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨r,j,time.ge⟩),
    l,r,j,(mt le).trans_eq time,rfl⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.History
variable {t : ℕ → ℝ} {i i' : ℕ} {f : ℕ → P → ℝ}
variable {s : Key P} {z : P → ℕ → ℕ} {δ : Line → ℕ} {w : Line → Box × ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def account (A : Finset P) (T : Finset Line) (p : Marks) (v : Line → ℝ)
    (g : P → ℕ) (m n : ℕ) (t : ℕ → ℝ) (f : ℕ → P → ℝ) :=
  (stamps A f (starts T p v g m t) m n).biUnion fun s =>
    (options A T p v g m t f s).image
      (fun a => (s.1.1,(s.1.2,s.2.1),a))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fee (k H : ℕ) := H*(5*(3*k+1)+9)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma account_size (o : Marked A T p) (cost : m*(A.image g).card ≤ A.card)
    (mp : 0 < m) (ma : m ≤ A.card) (mt : Monotone t)
    (lim : Limited A f k) (s : Once f) (dep : Depth A T p v g H) (n : ℕ) :
    (account A T p v g m n t f).card*m ≤ fee k H*A.card^2 := by
  let z := starts T p v g m t
  have each (a) (e : a ∈ stamps A f z m n) :
      (options A T p v g m t f a).card ≤ H :=
    dep _ (unstamp e).1 _
  have b : (account A T p v g m n t f).card ≤ (stamps A f z m n).card*H := by
    refine card_biUnion_le.trans ((sum_le_sum (fun a e =>
      card_image_le.trans (each a e))).trans_eq ?_)
    rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right m b).trans ?_
  rw [mul_comm _ H,mul_assoc,fee,mul_assoc]
  exact Nat.mul_le_mul_left _ (stamp_count lim mp ma s (meter o cost v mt) n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma entry (o : Marked A T p) (cost : m*(A.image g).card ≤ A.card)
    (mp : 0 < m) (mt : Monotone t) (mem : q ∈ A) (r : l ∈ T) (j : q ∈ l)
    (time : t i = v l) (le : i ≤ n) (f : ℕ → P → ℝ) :
    (q,box A f m i q,paint p g l) ∈ account A T p v g m n t f :=
  mem_biUnion.mpr ⟨_,in_stamps mem le,mem_image.mpr
    ⟨_,pay o cost mp mt mem r j time rfl,rfl⟩⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev SectionID := Box × ℕ
variable {w : Line → SectionID} {r : SectionID}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def part (T : Finset Line) (w : Line → SectionID) (r : SectionID) :=
  T.filter fun l => w l = r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def support (p : Marks) (T : Finset Line) : Finset P :=
  T.biUnion fun l => univ.image (p l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma in_support {x : P} :
    x ∈ support p T ↔ ∃ l ∈ T, ∃ i, p l i = x := by
  simp only [support,mem_biUnion,mem_image,mem_univ,true_and]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma supported (p : Marks) (e : l ∈ T) (i : Fin 3) : p l i ∈ support p T :=
  in_support.mpr ⟨l,e,i,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma support_sub (o : Marked A T p) (s : U ⊆ T) : support p U ⊆ A := by
  intro x a
  obtain ⟨l,b,i,rfl⟩ := in_support.mp a
  exact ((o _ (s b)).2.1 i).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma support_bound (o : Marked A T p) (s : U ⊆ T) : U.card ≤ (support p U).card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun l => (p l 0,p l 1))
  · exact fun l a => mem_product.mpr ⟨supported _ a _,supported _ a _⟩
  intro i a j b e
  obtain ⟨g,u⟩ := Prod.mk.inj e
  exact OMA.R_Green69_green_69_R1_H2_R1.marked_pair_unique o 0 i (s a) j (s b) g u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def visits (T : Finset Line) (w : Line → SectionID) (p : Marks) : Finset (P × SectionID) :=
  (T.image w).biUnion fun r => (support p (part T w r)).image fun q => (q,r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma visit_card (T : Finset Line) (w : Line → SectionID) (p : Marks) :
    (visits T w p).card = ∑ r ∈ T.image w, (support p (part T w r)).card := by
  unfold visits
  rw [card_biUnion]
  · exact sum_congr rfl fun r _ => card_image_of_injective _ fun _ _ eq => (Prod.mk.inj eq).1
  intro a _ b _ ne
  apply Finset.disjoint_left.mpr
  intro v i j
  obtain ⟨u,_,rfl⟩ := mem_image.mp i
  obtain ⟨u',_,eq⟩ := mem_image.mp j
  exact ne (Prod.mk.inj eq).2.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma visit_mem {u : P × SectionID} (e : u ∈ visits T w p) :
    ∃ l ∈ T, ∃ i, (p l i,w l) = u := by
  obtain ⟨r,_,m⟩ := mem_biUnion.mp e
  obtain ⟨a,b,rfl⟩ := mem_image.mp m
  obtain ⟨l,c,i,rfl⟩ := in_support.mp b
  obtain ⟨t,h⟩ := mem_filter.mp c
  exact ⟨l,t,i,congrArg (fun r => (p l i,r)) h⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.History
variable {t : ℕ → ℝ} {i i' : ℕ} {f : ℕ → P → ℝ}
variable {s : Key P} {z : P → ℕ → ℕ} {δ : Line → ℕ} {w : Line → Box × ℕ}
variable {r : SectionID}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Partition (A : Finset P) (T : Finset Line) (p : Marks)
    (g : P → ℕ) (k m L : ℕ) where
  idx : Line → SectionID
  size : ∀ r, (support p (part T idx r)).card ≤ (3*k+1)*m
  group : ∀ l ∈ T, (idx l).2 = g (p l 0)
  cost : (visits T idx p).card*m ≤ L*A.card^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem partition (o : Marked A T p) (cap : Green69.AtMostOnLine k A) (e : Dates T h v)
    (cost : m*(A.image g).card ≤ A.card)
    (mp : 0 < m) (ma : m ≤ A.card) (dep : Depth A T p v g H) :
    Nonempty (Partition A T p g k m (fee k H)) := by
  obtain ⟨t,mono,all⟩ := timeline (T.image v)
  let n := (T.image v).card
  have dates' (l) (j : l ∈ T) := all _ (mem_image_of_mem v j)
  choose! u le time using dates'
  let f : ℕ → P → ℝ := fun i => val h (t i)
  let w (l : Line) := (box A f m (u l) (p l 0),paint p g l)
  have lim : Limited A f k := fiber_cap cap h t
  have once : Once f := linear_once Prod.snd (coord h) mono
  have eq (l) (j : l ∈ T) (i : Fin 3) : box A f m (u l) (p l i) = (w l).1 := by
    have a : f (u l) (p l i) = f (u l) (p l 0) := by
      unfold f
      rw [time _ j]
      exact e l j _ ((o _ j).2.1 i).2 _ ((o _ j).2.1 0).2
    unfold w Sweep.box
    rw [same_level a]
  refine ⟨w,?_,fun _ _ => rfl,?_⟩
  · intro r
    refine (card_le_card ?_).trans (pool_le lim mp n r.1)
    intro q hq
    obtain ⟨l,b,i,rfl⟩ := in_support.mp hq
    obtain ⟨s,idx⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨((o l s).2.1 i).1,u l,le l s,(eq l s i).trans (congrArg Prod.fst idx)⟩
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (account_size o cost mp ma mono lim once dep n)
  intro a ha
  obtain ⟨l,b,i,rfl⟩ := visit_mem ha
  have s := ((o l b).2.1 i)
  have z := entry o cost mp mono s.1 b s.2 (time l b) (le l b) f
  rw [eq l b i] at z
  exact z
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Word (n : ℕ) := Fin 3 → Fin (n+1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma number (A : Finset P) (s : A.card ≤ n) :
    ∃ f : P → Fin (n+1), Set.InjOn f A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card (Fin (n+1)) by
      simpa using s.trans (Nat.le_succ n))
  let f (x : P) := if w : x ∈ A then e ⟨x,w⟩ else 0
  refine ⟨f,?_⟩
  intro x a y b h
  change x ∈ A at a
  change y ∈ A at b
  have eq : e ⟨x,a⟩ = e ⟨y,b⟩ := by simpa only [f,dif_pos a,dif_pos b] using h
  exact congrArg Subtype.val (e.injective eq)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Names (T : Finset Line) (p : Marks) (w : Line → SectionID)
    (f : Line → Word n) : Prop where
  across : ∀ l ∈ T, ∀ j ∈ T, (w l).2 = (w j).2 →
    (f l 0 = f j 0 ↔ p l 0 = p j 0)
  here : ∀ l ∈ T, ∀ j ∈ T, w l = w j → ∀ i, f l i = f j i ↔ p l i = p j i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma family {J : Type} (B : J → Finset P) (sz : ∀ i, (B i).card ≤ n) :
    ∃ e : J → P → Fin (n+1), ∀ i j x y, i = j → x ∈ B i → y ∈ B j →
      (e i x = e j y ↔ x = y) := by
  choose e b using fun i => number (B i) (sz i)
  refine ⟨e,?_⟩
  rintro i j x y rfl hx hy
  exact ⟨fun eq => b i hx hy eq,congrArg (e i)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma names (o : Marked A T p) (d : Partition A T p g k m L)
    (small : ∀ a : ℕ, (A.filter fun q => g q = a).card ≤ n)
    (lo : (3*k+1)*m ≤ n) : ∃ f : Line → Word n, Names T p d.idx f := by
  let B (a : ℕ) := A.filter fun q => g q = a
  let Y (r : SectionID) := support p (part T d.idx r)
  obtain ⟨f,x⟩ := family B small
  obtain ⟨g',y⟩ := family Y (fun r => (d.size r).trans lo)
  let s (l : Line) (i : Fin 3) :=
    if i = 0 then f (d.idx l).2 (p l i) else g' (d.idx l) (p l i)
  have u (l) (a : l ∈ T) : p l 0 ∈ B (d.idx l).2 :=
    mem_filter.mpr ⟨((o _ a).2.1 0).1,(d.group l a).symm⟩
  have v (l) (a : l ∈ T) (i) : p l i ∈ Y (d.idx l) := by
    apply supported p (l := l) _ i
    exact mem_filter.mpr ⟨a,rfl⟩
  have fix (l) (a : l ∈ T) (j) (b : j ∈ T) (e : (d.idx l).2 = (d.idx j).2) :
      s l 0 = s j 0 ↔ p l 0 = p j 0 := by
    simp only [s,if_true]
    exact x _ _ _ _ e (u l a) (u j b)
  refine ⟨s,fix,?_⟩
  intro l a j b eq i
  by_cases z : i = 0
  · subst i
    exact fix _ a _ b (congrArg Prod.snd eq)
  simp only [s,if_neg z]
  exact y _ _ _ _ eq (v l a i) (v j b i)
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rich (T : Finset Line) (w : Line → SectionID) (p : Marks) (m R : ℕ) :=
  (T.image w).filter fun r => (support p (part T w r)).card*m ≤ R*(part T w r).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma weight (cost : (visits T w p).card*m ≤ L*A.card^2)
    (mass : A.card^2 ≤ C*T.card) (cp : 0 < C) (lp : 0 < L) :
    T.card ≤ 2*∑ r ∈ rich T w p m (2*L*C), (part T w r).card := by
  let R := 2*L*C
  have reduce (r : SectionID) (_ : r ∈ T.image w) :
      R*(part T w r).card ≤
        R*(if (support p (part T w r)).card*m ≤ R*(part T w r).card
          then (part T w r).card else 0) + (support p (part T w r)).card*m := by
    split_ifs with h
    · exact Nat.le_add_right ..
    rw [mul_zero,zero_add]
    exact (le_of_not_ge h)
  have q := sum_le_sum reduce
  have maps : Set.MapsTo w (↑T) (↑(T.image w)) := fun _ i => mem_image_of_mem w i
  have eq : ∑ r ∈ T.image w, (part T w r).card = T.card :=
    (card_eq_sum_card_fiberwise maps).symm
  rw [← mul_sum,eq,sum_add_distrib,← mul_sum,← sum_filter,← sum_mul,← visit_card] at q
  have lo := cost.trans (Nat.mul_le_mul_left _ mass)
  change R*T.card ≤ R*(∑ r ∈ rich T w p m R, (part T w r).card) + _ at q
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L*C by positivity)
  unfold R at q
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc] at q
  rw [mul_left_comm (L*C) 2,mul_assoc L C,mul_assoc L C]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma exists_part (a : r ∈ T.image w) : (part T w r).Nonempty := by
  obtain ⟨l,h,rfl⟩ := mem_image.mp a
  exact ⟨l,mem_filter.mpr ⟨h,rfl⟩⟩

end
end OrchardRoots.Sections
end
end
