import Conjectures.Erdos.P124.Part42
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

noncomputable def efPad (v : ℕ) (S : Finset ℕ) (i : ℕ) :=
  if h : i ∈ S.image (ecOrd S) then Classical.choose (mem_image.mp h) else v

lemma efPad.mem (v : ℕ) (S : Finset ℕ) (i : ℕ) : efPad v S i ∈ insert v S := by
  unfold efPad
  split
  next h => exact mem_insert_of_mem (Classical.choose_spec (mem_image.mp h)).1
  exact mem_insert_self _ _

lemma efPad.get (v : ℕ) (ht : t ∈ S) : efPad v S (ecOrd S t) = t := by
  have hh : ecOrd S t ∈ S.image (ecOrd S) := mem_image_of_mem _ ht
  rw [efPad,dite_eq_left hh]
  have hs := Classical.choose_spec (mem_image.mp hh)
  exact ecOrd_inj S hs.1 ht hs.2

lemma efPad.bound {F : Finset (Finset ℕ)} (h : ∀ S ∈ F, S ⊆ Ico u v ∧ S.card ≤ k) :
    F.card ≤ (v-u+1)^k := by
  let V := insert v (Ico u v)
  have he : V.card ≤ v-u+1 :=
    (card_insert_le _ _).trans_eq (by rw [Nat.card_Ico])
  apply le_trans _ (Nat.pow_le_pow_left he k)
  have hh : (efBox (fun _ : Fin k => V)).card = V.card^k := by
    have h1 := efBox.const (ι:=Fin k) V
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  rw [←hh]
  let g (S : Finset ℕ) (i : Fin k) := efPad v S i
  have hs (S) (hS : S ∈ F) (T) (hT : T ∈ F) (he : g S = g T) : S ⊆ T := by
    intro t ht
    let i : Fin k := ⟨ecOrd S t,(ecOrd_lt ht).trans_le (h _ hS).2⟩
    have hh : t = efPad v T i := (efPad.get v ht).symm.trans (congrFun he i)
    rcases mem_insert.mp (efPad.mem v T i) with h1|h1
    · exact False.elim ((mem_Ico.mp ((h _ hS).1 ht)).2.ne (hh.trans h1))
    exact hh.symm ▸ h1
  apply card_le_card_of_injOn g
  · intro S hS
    exact efBox.mem.mpr (fun i => insert_subset_insert v (h _ hS).1 (efPad.mem _ _ _))
  intro S hS T hT he
  exact Subset.antisymm (hs _ hS _ hT he) (hs _ hT _ hS he.symm)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efPeel_scale (hδ : 0 < ε) (h1 : epfLL n ≤ ε*k) (h2 : 1 ≤ ε^2*k) :
    ∃ m : ℕ, (m:ℝ) ≤ Real.exp (5*ε*k) ∧
      Real.exp (-(Real.exp (-(ε*k))*m))*((n:ℝ)+1)^k < 1 := by
  let m := ⌈Real.exp (4*ε*k)⌉₊
  have hh := (ecLL_one n).trans h1
  have he : 1 ≤ Real.exp (4*ε*k) := Real.one_le_exp_iff.mpr (by positivity)
  have he' : 2 ≤ Real.exp (ε*k) := by linarith only [Real.add_one_le_exp (ε*k),hh]
  refine ⟨m,?_,?_⟩
  · have hm : (m:ℝ) < Real.exp (4*ε*k)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show 5*ε*(k:ℝ) = ε*k + 4*ε*k by ring,Real.exp_add]
    linarith only [hm,he,mul_le_mul_of_nonneg_right he' (by linarith : 0 ≤ Real.exp (4*ε*k))]
  have hl : Real.log ((n:ℝ)+1) ≤ Real.exp (ε*k) := by
    apply le_trans (Real.log_le_log (by positivity) (show (n:ℝ)+1 ≤ n+4 by linarith))
    rw [←Real.log_le_iff_le_exp (by linarith only [ecReal_one n] : 0 < Real.log ((n:ℝ)+4))]
    unfold epfLL at h1
    linarith
  have hk : (k:ℝ) < Real.exp (2*ε*k) := by
    rw [show 2*ε*(k:ℝ) = ε*k+ε*k by ring,Real.exp_add]
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) k)
    have h4 := Real.add_one_le_exp (ε*k)
    nlinarith
  have hm : Real.exp (4*ε*k) ≤ (m:ℝ) := Nat.le_ceil _
  have h3 := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(ε*k))).le
  rw [←Real.exp_add] at h3
  have h4 : k*Real.log ((n:ℝ)+1) < Real.exp (-(ε*k))*m := by
    apply lt_of_lt_of_le _ h3
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    rw [show -(ε*(k:ℝ))+4*ε*k = 2*ε*k+ε*k by ring,Real.exp_add]
    exact mul_lt_mul_of_pos_right hk (Real.exp_pos _)
  rw [←Real.exp_log (pow_pos (by positivity : 0 < (n:ℝ)+1) k),Real.log_pow,
    ←Real.exp_add,Real.exp_lt_one_iff]
  linarith only [h4]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

def efValid (B : Finset ℕ) (u v k : ℕ) (A x : ℝ) :=
  |x| * 2^u ≤ A ∧ (epfSupport B u v x).card ≤ k

lemma efSelect (B : Finset ℕ) (u v k : ℕ) (A : ℝ) :
    ∃ X : Finset ℝ, X.card ≤ (v-u+1)^k ∧ (∀ x ∈ X, efValid B u v k A x) ∧
      ∀ x, efValid B u v k A x → ∃ y ∈ X, epfSupport B u v x = epfSupport B u v y := by
  let F := (Ico u v).powerset.filter (fun S =>
    ∃ x, efValid B u v k A x ∧ epfSupport B u v x = S)
  choose! f hf using fun S (hs : S ∈ F) => (mem_filter.mp hs).2
  have hh : F.card ≤ (v-u+1)^k := by
    apply efPad.bound
    intro S hs
    exact ⟨mem_powerset.mp (mem_filter.mp hs).1,
      (congrArg Finset.card (hf _ hs).2).symm.le.trans (hf _ hs).1.2⟩
  refine ⟨F.image f,card_image_le.trans hh,?_,?_⟩
  · intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    exact (hf _ hs).1
  intro x hx
  have hs : epfSupport B u v x ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),x,hx,rfl⟩
  exact ⟨_,mem_image_of_mem f hs,(hf _ hs).2.symm⟩

def efRich (B : Finset ℕ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
  ∀ u v k : ℕ, u ≤ v → C*epfLL (v-u) ≤ (k:ℝ) →
    ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, efValid B u v k A x) →
    ∃ U : Finset ℕ, U ⊆ Ico u v ∧ (U.card:ℝ) ≤ C*k ∧
      ∃ Y : Finset ℝ, Y ⊆ X ∧ (∀ x ∈ Y, epfSupport B u v x ⊆ U) ∧
        X.card ≤ (Y.card:ℝ)*Real.exp (ε*k)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

lemma efRich.clock (h : efRich B) : epfClockCover B := by
  intro ε A hε hA
  let δ := ε/5
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hc⟩ := h δ A hd hA
  let M := max C (max (1/δ) (1/δ^2))
  have hM : C ≤ M := le_max_left _ _
  refine ⟨M,hC.trans hM,?_⟩
  intro u v k hu hk
  have he := ecLL_one (v-u)
  have hc' := (mul_le_mul_of_nonneg_right hM (zero_le_one.trans he)).trans hk
  have h1 : epfLL (v-u) ≤ δ*k := by
    have hh := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right C _))
      (zero_le_one.trans he)).trans hk
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd,mul_comm] at hh
    exact hh
  have h2 : 1 ≤ δ^2*k := by
    have hh : 1/δ^2 ≤ k := ((le_max_right _ _).trans (le_max_right C _)).trans
      ((le_mul_of_one_le_right (zero_le_one.trans (hC.trans hM)) he).trans hk)
    rw [div_le_iff₀ (by positivity),mul_comm] at hh
    exact hh
  obtain ⟨m,hm,hm'⟩ := efPeel_scale hd h1 h2
  obtain ⟨X,hx,hx',hf⟩ := efSelect B u v k A
  have hp (Y : Finset ℝ) (hy : Y ⊆ X) (hy' : Y.Nonempty) :
      ∃ U : Finset ℕ, U ⊆ Ico u v ∧ (U.card:ℝ) ≤ M*k ∧
        ∃ Z : Finset ℝ, Z ⊆ Y ∧ (∀ x ∈ Z, epfSupport B u v x ⊆ U) ∧
          Real.exp (-(δ*k))*Y.card ≤ Z.card := by
    obtain ⟨U,hu,hc,Z,hz,hz',hh⟩ := hc u v k hu hc' Y hy' (fun x h => hx' _ (hy h))
    refine ⟨U,hu,hc.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)),Z,hz,hz',?_⟩
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    exact hh
  obtain ⟨V,hv,hv',Y,hy,hc',hz'⟩ := efPeel _ X _ hp m
  have hh : (X.card:ℝ) ≤ ((v-u:ℕ)+1:ℝ)^k := by exact_mod_cast hx
  have h0 := hc'.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh
    (Real.exp_pos _).le) hm')
  rw [show 5*δ = ε by unfold δ; ring] at hm
  refine ⟨V,(Nat.cast_le.mpr hv).trans hm,hv',?_⟩
  intro x hx hk
  obtain ⟨y,hy,he⟩ := hf x ⟨hx,hk⟩
  have hn : y ∉ Y := fun h =>
    h0.not_ge (by exact_mod_cast (show 1 ≤ Y.card from card_pos.mpr ⟨_,h⟩))
  obtain ⟨U,hu,hf⟩ := hz' y hy hn
  exact ⟨U,hu,he.symm ▸ hf⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

def efEnergy (B : Finset ℕ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∃ C : ℝ, 1 ≤ C ∧ ∃ r : ℕ, 1 ≤ r ∧
  ∀ u v k : ℕ, u ≤ v → C*epfLL (v-u) ≤ (k:ℝ) →
    ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, efValid B u v k A x) →
    ∃ (R : Finset (Fin r → ℝ)) (σ : Fin r → ℤ),
      R ⊆ efBox (fun _ => X) ∧ R.Nonempty ∧ (∀ i, |σ i| = 1) ∧
      (∀ f ∈ R, efClose σ v f) ∧ (X.card:ℝ)^r ≤ R.card*(Real.exp (ε*k))^r

lemma efEnergy.invert (hr : 1 ≤ r) (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : x^r ≤ z*(Real.exp a)^r)
    (h2 : z^4 ≤ (x^3*(y*Real.exp a))^r) :
    x ≤ y*Real.exp (5*a) := by
  have hh := (pow_le_pow_left₀ (by positivity) h1 4).trans
    ((mul_pow z ((Real.exp a)^r) 4).le.trans
      (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [←pow_mul,←pow_mul (Real.exp _),mul_comm r (4:ℕ),pow_mul,pow_mul,←mul_pow] at hh
  have h3 : x^4 ≤ x^3*(y*Real.exp a)*(Real.exp a)^4 :=
    le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (by positivity) hh
  rw [show 5*a = a+a+a+a+a by ring,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add]
  apply le_of_mul_le_mul_left _ (pow_pos hx 3)
  linarith only [h3]

lemma efEnergy.clock (hr : ∀ d ∈ B, 2 ≤ d) (h : efEnergy B) : epfClockCover B := by
  apply efRich.clock
  intro ε A hε hA
  let δ := ε/5
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,r,hR,he⟩ := h δ A hd hA
  obtain ⟨b,hb⟩ := efWidth.exists B
  let w := b+Nat.log 2 (r+1)+1
  let M := max C (efCap r w δ+w)
  have hM : C ≤ M := le_max_left _ _
  refine ⟨M,hC.trans hM,?_⟩
  intro u v k hu hk X hx hx'
  have he' := ecLL_one (v-u)
  have hc' := (mul_le_mul_of_nonneg_right hM (zero_le_one.trans he')).trans hk
  have hk' : (1:ℝ) ≤ k := (one_le_mul_of_one_le_of_one_le hC he').trans hc'
  obtain ⟨R,σ,ht,hn,hs,hf,h1⟩ := he u v k hu hc' X hx hx'
  let : Nonempty (Fin r) := ⟨⟨0,hR⟩⟩
  have hw : efWidth B (Fintype.card (Fin r)) w := by rw [Fintype.card_fin]; exact hb r
  obtain ⟨U,hu,hc,Y,hy,hy',hq,h2⟩ :=
    efAngular (u:=u) (v:=v) (k:=k) hr hw (Nat.succ_pos _) (fun x hx => (hx' x hx).2)
      hs ht hn hf hd
  rw [Fintype.card_fin] at hc h2
  refine ⟨U,hu,hc.trans ?_,Y,hy,hq,?_⟩
  · have hh : efCap r w δ + w ≤ M := le_max_right _ _
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) hk')
  have hh := efEnergy.invert hR (show (0:ℝ) < X.card by exact_mod_cast card_pos.mpr hx)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2
  rwa [show 5*(δ*k) = ε*k by dsimp [δ]; ring] at hh

end
end

section EPAdaptAPI
open Finset
open scoped Classical

def efaSign (n : ℕ) (i : Fin (n+n)) : ℤ := if i.val<n then 1 else -1

noncomputable def efaOld (B : Finset ℕ) (u : ℕ) (x : ℝ) (b : B) : ℤ :=
  epfRound ((epfQ b u:ℝ)*x)

noncomputable def efaSum (B : Finset ℕ) (n u : ℕ) (f : Fin (n+n) → ℝ) (b : B) : ℤ :=
  ∑ i, efaSign n i * efaOld B u (f i) b

noncomputable def efaZero (B : Finset ℕ) (n u : ℕ) (X : Finset ℝ) :=
  (efBox (fun _ : Fin (n+n) => X)).filter (fun f => efaSum B n u f = 0)

def efaRecord (n : ℕ) (t : ℝ → ℕ) (R : Finset (Fin (n+n) → ℝ)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n+n)), ∃ I : Finset (Fin n), n ≤ 2*I.card ∧
  ∀ i ∈ I, ∀ f ∈ R, ∀ g ∈ R,
    (∀ j : Fin n, j < i → f (σ (Fin.castAdd n j)) = g (σ (Fin.castAdd n j))) →
    t (f (σ (Fin.castAdd n i))) = t (g (σ (Fin.castAdd n i)))

def efaCover (B : Finset ℕ) (n u : ℕ) (X : Finset ℝ) (t : ℝ → ℕ) (H : ℝ) : Prop :=
  ∃ J : Finset (Finset (Fin (n+n) → ℝ)), (J.card:ℝ) ≤ Real.exp H ∧
    (∀ R ∈ J, efaRecord n t R) ∧ efaZero B n u X ⊆ J.biUnion id

def efaAppend (B : Finset ℕ) (n u v : ℕ) (X : Finset ℝ) (H : ℝ) : Prop :=
  (((efaZero B n u X).image (efaSum B n v)).card:ℝ) ≤ Real.exp H

def efaPath (B : Finset ℕ) (v n : ℕ) : ℕ → ℕ → Finset ℝ → ℝ → Prop
  | 0, u, _, E => u=v ∧ 0 ≤ E
  | m+1, u, X, E =>
    ∃ (t : ℝ → ℕ) (a : ℕ → ℕ) (H : ℝ) (Q : ℕ → ℝ),
      efaCover B n u X t H ∧
      ∀ j ∈ X.image t, H + Q j ≤ E ∧
        efaAppend B n u (a j) (X.filter (fun x => t x = j)) H ∧
        efaPath B v n m (a j) (X.filter (fun x => t x = j)) (Q j)

def efaSetup (B : Finset ℕ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∃ C : ℝ, 1 ≤ C ∧ ∃ Q : ℕ,
  ∀ u v k : ℕ, u ≤ v → C*epfLL (v-u) ≤ (k:ℝ) →
    ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, efValid B u v k A x) →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ Y : Finset ℝ, Y ⊆ X ∧ (X.card:ℝ) ≤ Y.card*Real.exp (ε*k) ∧
      ∃ m : ℕ, efaPath B v (2^q) m u Y (ε*(2:ℝ)^q*k)

end EPAdaptAPI

section EPAdaptPoly
open Finset AddMonoidAlgebra
open scoped Classical
abbrev efaPoly (G : Type) [AddCommGroup G] := AddMonoidAlgebra ℝ G
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

noncomputable def efaRev (G : Type) [AddCommGroup G] : efaPoly G ≃+* efaPoly G :=
  mapDomainRingEquiv ℝ (AddEquiv.neg G)

noncomputable def efaAt (f : efaPoly G) := f.coeff 0
noncomputable def efaSq (f : efaPoly G) := f * efaRev G f
noncomputable def efaDot (g : G) : efaPoly G := single g 1

def efaPos (f : efaPoly G) : Prop := ∀ i, 0 ≤ f.coeff i
def efaLE (f g : efaPoly G) : Prop := ∀ i, f.coeff i ≤ g.coeff i

lemma efa_rev_coeff (f : efaPoly G) (x : G) :
    (efaRev G f).coeff x = f.coeff (-x) := by
  rw [efaRev,coeff_mapDomainRingEquiv]
  rfl

lemma efa_rev_rev (f : efaPoly G) : efaRev G (efaRev G f) = f := by
  ext x
  rw [efa_rev_coeff,efa_rev_coeff,neg_neg]

lemma efa_at_rev (f : efaPoly G) : efaAt (efaRev G f) = efaAt f := by
  rw [efaAt,efaAt,efa_rev_coeff,neg_zero]

lemma efa_rev_sq (f : efaPoly G) : efaRev G (efaSq f) = efaSq f := by
  rw [efaSq,map_mul,efa_rev_rev,mul_comm]

lemma efa_sq_rev (f : efaPoly G) : efaSq (efaRev G f) = efaSq f := by
  rw [efaSq,efaSq,efa_rev_rev,mul_comm]

lemma efa_sq_mul (f g : efaPoly G) : efaSq (f*g) = efaSq f * efaSq g := by
  rw [efaSq,efaSq,efaSq,map_mul];ring

lemma efa_sq_pow (f : efaPoly G) (n : ℕ) : efaSq (f^n) = (efaSq f)^n := by
  rw [efaSq,efaSq,map_pow,mul_pow]

lemma efa_sq_one : efaSq (1:efaPoly G) = 1 := by rw [efaSq,map_one,mul_one]

lemma efa_sq_self (h : efaRev G f=f) : efaSq f = f^2 := by rw [efaSq,h,sq]

lemma efa_dot_coeff (x y : G) :
    (efaDot x).coeff y = (if x=y then 1 else 0) := by
  rw [efaDot,coeff_single,Finsupp.single_apply]

lemma efa_dot_mul (x y : G) : efaDot x * efaDot y = efaDot (x+y) := by
  simp only [efaDot,single_mul_single,one_mul]

lemma efa_dot_zero : efaDot (0:G) = 1 := rfl

lemma efa_rev_dot (x : G) : efaRev G (efaDot x) = efaDot (-x) := by
  ext y
  rw [efa_rev_coeff,efa_dot_coeff,efa_dot_coeff,neg_eq_iff_eq_neg]

lemma efa_dot_sq (x : G) : efaSq (efaDot x) = 1 := by
  rw [efaSq,efa_rev_dot,efa_dot_mul,add_neg_cancel,efa_dot_zero]

lemma efa_at_one : efaAt (1:efaPoly G)=1 := by
  rw [efaAt,← efa_dot_zero,efa_dot_coeff,ite_eq_left rfl]

lemma efa_at_sum (S : Finset ι) (F : ι → efaPoly G) :
    efaAt (∑ i∈S,F i) = ∑ i∈S,efaAt (F i) := by
  simp only [efaAt,coeff_sum,Finsupp.finsetSum_apply]

lemma efa_at_add (f g : efaPoly G) : efaAt (f+g) = efaAt f + efaAt g := rfl
lemma efa_at_sub (f g : efaPoly G) : efaAt (f-g) = efaAt f - efaAt g := rfl

lemma efa_at_shift (f : efaPoly G) (z : G) :
    efaAt (f*efaDot (-z)) = f.coeff z := by
  rw [efaAt,efaDot,coeff_mul,coeff_single,Finsupp.sum]
  simp [Finsupp.sum,add_neg_eq_zero]
  exact Eq.symm

end EPAdaptPoly

section EPAdaptPos
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

lemma efaPos.at_zero (hf : efaPos f) : 0 ≤ efaAt f := hf 0
lemma efaLE.at_zero (hf : efaLE f g) : efaAt f ≤ efaAt g := hf 0
lemma efaLE.trans (h₁ : efaLE f g) (h₂ : efaLE g h) : efaLE f h :=
  fun i => (h₁ i).trans (h₂ i)
lemma efaLE.refl (f : efaPoly G) : efaLE f f := fun _ => le_rfl

lemma efaPos.zero : efaPos (0 : efaPoly G) := fun _ => le_rfl

lemma efaPos.dot (x : G) : efaPos (efaDot x) := by
  intro i
  rw [efa_dot_coeff]
  split <;> norm_num

lemma efaPos.one : efaPos (1 : efaPoly G) := by rw [← efa_dot_zero];exact .dot _

lemma efaPos.sum {F : ι → efaPoly G} (h : ∀ i∈S, efaPos (F i)) : efaPos (∑ i∈S,F i) := by
  intro x
  rw [coeff_sum,Finsupp.finsetSum_apply]
  exact sum_nonneg fun i hi => h i hi x

lemma efaPos.rev (hf : efaPos f) : efaPos (efaRev G f) := by
  intro x
  rw [efa_rev_coeff]
  exact hf _

lemma efaPos.mul (hf : efaPos f) (hg : efaPos g) : efaPos (f*g) := by
  intro x
  rw [coeff_mul]
  simp only [Finsupp.sum]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (hf _) (hg _)
  · exact le_rfl

lemma efaPos.sq (hf : efaPos f) : efaPos (efaSq f) := hf.mul hf.rev

lemma efaPos.pow (hf : efaPos f) (n : ℕ) : efaPos (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact .one
  | succ n ih => rw [pow_succ];exact ih.mul hf

lemma efaPos.prod {F : ι → efaPoly G} (h : ∀ i∈S, efaPos (F i)) : efaPos (∏ i∈S,F i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact .one
  | @insert a S ha ih =>
    rw [prod_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma efaLE.sub_iff : efaPos (g-f) ↔ efaLE f g := by
  simp only [efaPos,efaLE,coeff_sub,Finsupp.sub_apply,sub_nonneg]

lemma efaLE.mul_right (h : efaLE f g) (hw : efaPos w) : efaLE (f*w) (g*w) := by
  rw [← efaLE.sub_iff,← sub_mul]
  exact (efaLE.sub_iff.mpr h).mul hw

lemma efaLE.mul_left (h : efaLE f g) (hw : efaPos w) : efaLE (w*f) (w*g) := by
  rw [mul_comm w,mul_comm w]
  exact h.mul_right hw

lemma efaLE.rev (h : efaLE f g) : efaLE (efaRev G f) (efaRev G g) := by
  intro x
  rw [efa_rev_coeff,efa_rev_coeff]
  exact h _

lemma efaLE.sq (h : efaLE f g) (hf : efaPos f) : efaLE (efaSq f) (efaSq g) :=
  (h.mul_right hf.rev).trans (h.rev.mul_left (fun x => (hf x).trans (h x)))

lemma efaLE.sum {F Q : ι → efaPoly G} (h : ∀ i∈S, efaLE (F i) (Q i)) :
    efaLE (∑ i∈S,F i) (∑ i∈S,Q i) := by
  intro x
  rw [coeff_sum,coeff_sum,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  exact sum_le_sum fun i hi => h i hi x

lemma efaLE.sum_subset {S T : Finset ι} {F : ι → efaPoly G}
    (h : S⊆T) (hp : ∀ i∈T, efaPos (F i)) : efaLE (∑ i∈S,F i) (∑ i∈T,F i) := by
  intro x
  rw [coeff_sum,coeff_sum,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  exact sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hp i hi x)

end EPAdaptPos

section EPAdaptTrace
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

lemma efa_at_weight (f : efaPoly G) (z : G) (a : ℝ) :
    efaAt (f * efaRev G (single z a)) = f.coeff z * a := by
  have he : efaRev G (single z a) = a • efaDot (-z) := by
    ext x
    rw [efa_rev_coeff,coeff_single,Finsupp.single_apply,coeff_smul,
      Finsupp.smul_apply,efa_dot_coeff,neg_eq_iff_eq_neg]
    split <;> simp
  rw [he,mul_smul_comm,← efa_at_shift f z,efaAt,efaAt,coeff_smul,
    Finsupp.smul_apply,smul_eq_mul,mul_comm]

lemma efa_at_trace (f g : efaPoly G) {T : Finset G} (h : g.coeff.support ⊆ T) :
    efaAt (f * efaRev G g) = ∑ z∈T,f.coeff z * g.coeff z := by
  have he := sum_coeff_single g
  rw [Finsupp.sum_of_support_subset _ h _ (fun z hz => single_zero z)] at he
  conv_lhs => arg 1; arg 2; rw [← he]
  rw [map_sum,mul_sum,efa_at_sum]
  exact sum_congr rfl fun z _ => efa_at_weight _ _ _

lemma efa_at_sq (f : efaPoly G) {T : Finset G} (h : f.coeff.support ⊆ T) :
    efaAt (efaSq f) = ∑ z∈T,(f.coeff z)^2 := by
  rw [efaSq,efa_at_trace _ _ h]
  simp only [sq]

lemma efa_sq_nn (f : efaPoly G) : 0 ≤ efaAt (efaSq f) := by
  rw [efa_at_sq f (Subset.refl _)]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma efa_trace_cs (f g : efaPoly G) :
    efaAt (f*efaRev G g)^2 ≤ efaAt (efaSq f)*efaAt (efaSq g) := by
  let T := f.coeff.support ∪ g.coeff.support
  have hf : f.coeff.support ⊆ T := subset_union_left
  have hg : g.coeff.support ⊆ T := subset_union_right
  rw [efa_at_trace _ _ hg,efa_at_sq _ hf,efa_at_sq _ hg]
  exact sum_mul_sq_le_sq_mul_sq T _ _

lemma efa_cs (f g : efaPoly G) :
    efaAt (f*g)^2 ≤ efaAt (efaSq f)*efaAt (efaSq g) := by
  simpa only [efa_rev_rev,efa_sq_rev] using efa_trace_cs f (efaRev G g)

lemma efa_at_max (f : efaPoly G) (z : G) :
    (efaSq f).coeff z ≤ efaAt (efaSq f) := by
  have he := efa_cs (f*efaDot (-z)) (efaRev G f)
  rw [efa_sq_mul,efa_dot_sq,mul_one,efa_sq_rev,← sq,
    show f*efaDot (-z)*efaRev G f = efaSq f*efaDot (-z) by unfold efaSq;ring,
    efa_at_shift] at he
  exact le_of_sq_le_sq he (efa_sq_nn _)

lemma efa_double (f : efaPoly G) (n : ℕ) :
    efaAt (efaSq f ^ n)^2 ≤ efaAt (efaSq f ^ (n*2)) := by
  have he := efa_cs (efaSq f^n) 1
  rwa [mul_one,efa_sq_one,efa_at_one,mul_one,
    efa_sq_self (by rw [map_pow,efa_rev_sq] : efaRev G (efaSq f^n)=_),
    ← pow_mul] at he

end EPAdaptTrace

section EPAdaptTest
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

def efaTest (w : efaPoly G) : Prop :=
  efaPos w ∧ efaRev G w = w ∧ ∀ f, 0 ≤ efaAt (efaSq f*w)

lemma efaTest.one : efaTest (1 : efaPoly G) :=
  ⟨efaPos.one,map_one _,fun _ => by rw [mul_one];exact efa_sq_nn _⟩

lemma efaTest.mul (hw : efaTest w) (hf : efaPos f) : efaTest (efaSq f*w) := by
  refine ⟨hf.sq.mul hw.1,by rw [map_mul,efa_rev_sq,hw.2.1],?_⟩
  intro g
  rw [← mul_assoc,← efa_sq_mul]
  exact hw.2.2 _

lemma efaTest.sum (hw : efaTest w) {F : ι → efaPoly G} (h : ∀ i∈S,efaPos (F i)) :
    efaTest ((∑ i∈S,efaSq (F i))*w) := by
  refine ⟨(efaPos.sum (fun i hi => (h i hi).sq)).mul hw.1,?_,?_⟩
  · rw [map_mul,map_sum,hw.2.1]
    simp only [efa_rev_sq]
  intro f
  rw [sum_mul,mul_sum,efa_at_sum]
  exact sum_nonneg fun i hi => (hw.mul (h i hi)).2.2 _

lemma efaTest.swap (hw : efaTest w) (a b f g : efaPoly G) :
    2*efaAt ((a*f)*efaRev G (b*g)*w) ≤
      efaAt (efaSq (a*efaRev G g)*w) + efaAt (efaSq (b*efaRev G f)*w) := by
  have hh := hw.2.2 (a*efaRev G g - b*efaRev G f)
  have he : efaSq (a*efaRev G g - b*efaRev G f)*w =
      efaSq (a*efaRev G g)*w + efaSq (b*efaRev G f)*w -
      (a*f)*efaRev G (b*g)*w - efaRev G ((a*f)*efaRev G (b*g)*w) := by
    simp only [efaSq,map_mul,map_sub,efa_rev_rev,hw.2.1]
    ring
  rw [he,efa_at_sub,efa_at_sub,efa_at_add,efa_at_rev] at hh
  linarith only [hh]

lemma efa_squares_le {A : ι → efaPoly G} (ha : ∀ i∈S,efaPos (A i)) :
    efaLE (∑ i∈S,efaSq (A i)) (efaSq (∑ i∈S,A i)) := by
  have he : efaSq (∑ i∈S,A i) = ∑ i∈S, A i * efaRev G (∑ i∈S,A i) := by
    rw [efaSq,sum_mul]
  rw [he]
  refine efaLE.sum fun i hi => efaLE.mul_left (efaLE.rev ?_) (ha i hi)
  have hs : ({i}:Finset ι) ⊆ S := singleton_subset_iff.mpr hi
  simpa only [sum_singleton] using efaLE.sum_subset hs ha

end EPAdaptTest

section EPAdaptContract
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

lemma efa_sym_double (F H : ι → ι → ℝ)
    (h : ∀ i∈S,∀ j∈S,2*F i j ≤ H i j + H j i) :
    (∑ i∈S, ∑ j∈S,F i j) ≤ ∑ i∈S, ∑ j∈S,H i j := by
  have he := sum_le_sum (s:=S) (fun i hi => sum_le_sum (s:=S) (fun j hj => h i hi j hj))
  simp only [← mul_sum,sum_add_distrib] at he
  rw [sum_comm (s:=S) (t:=S) (f:=fun i j => H j i)] at he
  linarith only [he]

lemma efa_contract (hw : efaTest w) {A F : ι → efaPoly G}
    (ha : ∀ i∈S,efaPos (A i)) (hf : ∀ i∈S,efaPos (F i)) :
    efaAt (efaSq (∑ i∈S,A i*F i)*w) ≤
      efaAt (efaSq (∑ i∈S,A i) * ((∑ i∈S,efaSq (F i))*w)) := by
  refine le_trans ?_ ((efa_squares_le ha).mul_right (hw.sum hf).1).at_zero
  have hl : efaSq (∑ i∈S,A i*F i)*w =
      ∑ i∈S, ∑ j∈S, A i*F i*efaRev G (A j*F j)*w := by
    rw [efaSq,map_sum,sum_mul_sum]
    simp only [sum_mul]
  have hr : (∑ i∈S,efaSq (A i))*((∑ i∈S,efaSq (F i))*w) =
      ∑ i∈S,∑ j∈S,efaSq (A i*efaRev G (F j))*w := by
    rw [← mul_assoc,sum_mul_sum]
    simp only [sum_mul,efa_sq_mul,efa_sq_rev]
  rw [hl,hr]
  simp only [efa_at_sum]
  exact efa_sym_double _ _ fun i _ j _ => hw.swap (A i) (A j) (F i) (F j)

end EPAdaptContract

section EPAdaptHolder
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

lemma efa_holder (q : ℕ) {F : ι → efaPoly G} {D : ι → ℝ}
    (hc : S.card=2^q)
    (h : ∀ i∈S, efaPos (F i) ∧ efaRev G (F i) = F i ∧ 0 ≤ D i ∧
      efaAt (F i ^ (2^q:ℕ)) ≤ D i ^ (2^q:ℕ)) :
    efaAt (∏ i∈S,F i) ≤ ∏ i∈S,D i := by
  induction q generalizing S F D with
  | zero =>
    rw [pow_zero] at hc
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    simpa using (h i (mem_singleton_self _)).2.2.2
  | succ q ih =>
    rw [pow_succ] at hc
    obtain ⟨U,hu,hc'⟩ := exists_subset_card_eq (show 2^q ≤ S.card by omega)
    have h₁ (T : Finset ι) (ht : T ⊆ S) (ht' : T.card = 2^q) :
        efaAt (efaSq (∏ i∈T,F i)) ≤ (∏ i∈T,D i)^2 := by
      have he : efaRev G (∏ i∈T,F i) = ∏ i∈T,F i := by
        rw [map_prod]
        exact prod_congr rfl fun i hi => (h i (ht hi)).2.1
      rw [efa_sq_self he,← prod_pow,← prod_pow]
      apply ih ht'
      intro i hi
      obtain ⟨hf,hr,hd,hp⟩ := h i (ht hi)
      rw [← pow_mul,← pow_mul,← pow_succ']
      exact ⟨hf.pow _,by rw [map_pow,hr],sq_nonneg _,hp⟩
    have hc'' : (S\U).card = 2^q := by rw [card_sdiff_of_subset hu];omega
    have h₂ := h₁ U hu hc'
    have h₃ := h₁ _ sdiff_subset hc''
    apply le_of_sq_le_sq _ (prod_nonneg fun i hi => (h i hi).2.2.1)
    rw [← prod_sdiff hu,← prod_sdiff (f:=D) hu,mul_pow]
    exact (efa_cs _ _).trans (mul_le_mul h₃ h₂ (efa_sq_nn _) (sq_nonneg _))

lemma efa_minkowski {F : ι → efaPoly G} {D : ι → ℝ} (hn : n=2^q)
    (h : ∀ i∈S, efaPos (F i) ∧ efaRev G (F i) = F i ∧ 0 ≤ D i ∧
      efaAt (F i ^ n) ≤ D i ^ n) :
    efaAt ((∑ i∈S,F i)^n) ≤ (∑ i∈S,D i)^n := by
  have he {R : Type} [CommSemiring R] (f : ι → R) :
      (∑ i∈S,f i)^n = ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i : Fin n,f (x i) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_univ_sum (fun _ : Fin n => S) (fun _ i => f i)
  rw [he F,he D,efa_at_sum]
  apply sum_le_sum
  intro x hx
  refine efa_holder q (by rw [card_univ,Fintype.card_fin,hn]) ?_
  intro i _
  rw [← hn]
  exact h (x i) (Fintype.mem_piFinset.mp hx i)

end EPAdaptHolder

section EPAdaptBook
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

noncomputable def efaBook (X : Finset α) (g : α → G) : efaPoly G := ∑ x∈X,efaDot (g x)

noncomputable def efaMoment (n : ℕ) (X : Finset α) (g : α → G) :=
  efaAt (efaSq (efaBook X g) ^ n)

noncomputable def efaGram (n : ℕ) (X : Finset α) (g : α → G) :=
  (efaMoment n X g) ^ (n:ℝ)⁻¹

variable {b₁ b₂ : α → G} {s : ℤ}

lemma efa_book_pos (X : Finset α) (b : α → G) : efaPos (efaBook X b) :=
  efaPos.sum (fun _ _ => .dot _)

lemma efa_moment_nn (n : ℕ) (X : Finset α) (b : α → G) : 0 ≤ efaMoment n X b :=
  ((efa_book_pos X b).sq.pow n).at_zero

lemma efa_gram_nn (n : ℕ) (X : Finset α) (b : α → G) : 0 ≤ efaGram n X b :=
  Real.rpow_nonneg (efa_moment_nn _ _ _) _

lemma efa_gram_pow (hn : 0 < n) (X : Finset α) (b : α → G) :
    efaGram n X b ^ n = efaMoment n X b :=
  Real.rpow_inv_natCast_pow (efa_moment_nn _ _ _) hn.ne'

lemma efa_book_coeff (X : Finset α) (b : α → G) (z : G) :
    (efaBook X b).coeff z = ((X.filter (fun x => b x=z)).card:ℝ) := by
  simp only [efaBook,coeff_sum,Finsupp.finsetSum_apply,efa_dot_coeff,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma efa_book_mono (h : X⊆Y) (b : α → G) : efaLE (efaBook X b) (efaBook Y b) :=
  efaLE.sum_subset h (fun _ _ => .dot _)

lemma efa_book_neg (X : Finset α) (b : α → G) :
    efaBook X (fun x => -b x) = efaRev G (efaBook X b) := by
  rw [efaBook,efaBook,map_sum]
  simp only [efa_rev_dot]

lemma efa_book_sign (X : Finset α) (b : α → G) (hs : |s|=1) :
    efaSq (efaBook X (fun x => s • b x)) = efaSq (efaBook X b) := by
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hs with rfl|rfl
  · simp
  simp only [neg_smul,one_smul,efa_book_neg,efa_sq_rev]

end EPAdaptBook

section EPAdaptProduct
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

lemma efa_book_product (X : Finset α) (Y : Finset β) (b : α → G) (d : β → G) :
    efaBook (X ×ˢ Y) (fun z => b z.1 + d z.2) = efaBook X b * efaBook Y d := by
  rw [efaBook,efaBook,efaBook,sum_product,sum_mul_sum]
  simp only [efa_dot_mul]

lemma efa_book_prod (X : Finset α) (b : ι → α → G) [Fintype ι] :
    efaBook (efBox (fun _ : ι => X)) (fun f => ∑ i,b i (f i)) =
      ∏ i,efaBook X (b i) := by
  rw [efaBook,show (∏ i,efaBook X (b i)) = ∑ x ∈ efBox (fun _ : ι => X),∏ i,efaDot (b i (x i))
    from prod_univ_sum (fun _ : ι => X) (fun i a => efaDot (b i a))]
  apply sum_congr rfl
  intro f _
  suffices hh : ∀ T : Finset ι, efaDot (∑ i∈T,b i (f i)) = ∏ i∈T,efaDot (b i (f i)) from hh _
  intro T
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,efa_dot_zero]
  | @insert a T ha ih => rw [sum_insert ha,prod_insert ha,← ih,efa_dot_mul]

lemma efa_book_inj {Y : Finset β} (i : α → β) (hi : Set.InjOn i X) (hy : ∀ x∈X,i x∈Y)
    {b : α → G} {d : β → G} (h : ∀ x∈X,b x = d (i x)) :
    efaLE (efaBook X b) (efaBook Y d) := by
  have he : efaBook X b = efaBook (X.image i) d := by
    rw [efaBook,efaBook,sum_image hi]
    exact sum_congr rfl fun x hx => congrArg efaDot (h x hx)
  rw [he]
  exact efa_book_mono (image_subset_iff.mpr hy) _

end EPAdaptProduct

section EPAdaptMoment
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

def efaGather (b : α → G) (s : Fin n → ℤ) (x : Fin n → α) := ∑ i,s i • b (x i)

lemma efa_sign_abs (n : ℕ) (i : Fin (n+n)) : |efaSign n i| = 1 := by
  rw [efaSign];split <;> simp

lemma efa_sign_left (n : ℕ) (i : Fin n) : efaSign n (Fin.castAdd n i) = 1 :=
  ite_eq_left i.isLt

lemma efa_sign_right (n : ℕ) (i : Fin n) : efaSign n (Fin.natAdd n i) = -1 := by
  simp [efaSign]

lemma efa_gather_sq (X : Finset α) (b : α → G) (s : Fin n → ℤ) (hs : ∀ i, |s i|=1) :
    efaSq (efaBook (efBox (fun _ : Fin n => X)) (efaGather b s)) = efaSq (efaBook X b)^n := by
  unfold efaGather
  rw [efa_book_prod X (fun i x => s i • b x)]
  rw [efaSq,map_prod,← prod_mul_distrib]
  calc
    _ = ∏ _i : Fin n,efaSq (efaBook X b) :=
      prod_congr rfl fun i _ => efa_book_sign X b (hs i)
    _ = _ := by simp

lemma efa_gather_balanced (X : Finset α) (b : α → G) (n : ℕ) :
    efaBook (efBox (fun _ : Fin (n+n) => X)) (efaGather b (efaSign n)) =
      efaSq (efaBook X b)^n := by
  unfold efaGather
  rw [efa_book_prod X (fun i x => efaSign n i • b x),Fin.prod_univ_add]
  simp only [efa_sign_left,efa_sign_right,one_smul,neg_smul,efa_book_neg,
    prod_const,card_univ,Fintype.card_fin,efaSq,mul_pow]

lemma efa_moment_count (X : Finset α) (b : α → G) (n : ℕ) :
    efaMoment n X b =
      (((efBox (fun _ : Fin (n+n) => X)).filter
        (fun x => efaGather b (efaSign n) x = 0)).card:ℝ) := by
  rw [efaMoment,← efa_gather_balanced,efaAt,efa_book_coeff]

lemma efa_count_max (X : Finset α) (b : α → G) (n : ℕ) (z : G) :
    (((efBox (fun _ : Fin (n+n) => X)).filter
      (fun x => efaGather b (efaSign n) x = z)).card:ℝ) ≤ efaMoment n X b := by
  rw [← efa_book_coeff,efa_gather_balanced,efaMoment,← efa_sq_pow]
  exact efa_at_max _ _

lemma efa_sum_gather (B : Finset ℕ) (n u : ℕ) :
    efaSum B n u = efaGather (efaOld B u) (efaSign n) := by
  funext x b
  simp [efaSum,efaGather,Finset.sum_apply]

lemma efa_zero_count (B : Finset ℕ) (n u : ℕ) (X : Finset ℝ) :
    ((efaZero B n u X).card:ℝ) = efaMoment n X (efaOld B u) := by
  rw [efaZero,efa_sum_gather,efa_moment_count]
  congr 2
  ext; simp

end EPAdaptMoment

section EPAdaptHead
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}

def efaHead (j : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ := if i.val < j then x i else 0

def efaHist (t : ℝ → ℕ) (P : Finset (Fin n → ℝ)) (i : Fin n) : Prop :=
  ∀ x∈P,∀ y∈P,(∀ j : Fin n,j < i → x j=y j) → t (x i)=t (y i)

lemma efa_head_prev (x : Fin n → ℝ) (i : Fin n) :
    efaHead i.val (efaHead (i.val+1) x) = efaHead i.val x := by
  funext j
  unfold efaHead
  split_ifs <;> first | rfl | omega

lemma efa_head_self (x : Fin n → ℝ) (i : Fin n) :
    efaHead (i.val+1) x i = x i := ite_eq_left (Nat.lt_succ_self _)

lemma efa_head_done (x : Fin n → ℝ) :
    efaHead n x = x := by funext i; exact ite_eq_left i.isLt

lemma efa_head_inj (P : Finset (Fin n → ℝ)) (i : Fin n) :
    Set.InjOn (fun x => (efaHead i.val x,x i)) (P.image (efaHead (i.val+1))) := by
  intro x hx y hy he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hy
  simp only [Prod.mk.injEq,efa_head_prev,efa_head_self] at he
  funext j
  rcases lt_trichotomy j i with hj|rfl|hj
  · have hh := congrFun he.1 j
    have hh' : j.val < i.val := hj
    simpa [efaHead,hh',show j.val < i.val+1 by omega] using
      (show x j = y j by simpa [efaHead,hh'] using hh)
  · rw [efa_head_self,efa_head_self,he.2]
  · have hh' : ¬ j.val < i.val+1 := Nat.not_lt_of_ge hj
    simp [efaHead,hh']

lemma efa_head_sum {b : ℝ → G} (h0 : b 0 = 0)
    (s : Fin n → ℤ) (x : Fin n → ℝ) (i : Fin n) :
    efaGather b s (efaHead (i.val+1) x) =
      efaGather b s (efaHead i.val x) + s i • b (x i) := by
  unfold efaGather
  rw [← sum_ite_eq' univ i (fun j => s j • b (x j)) |>.trans
    (ite_eq_left (mem_univ i)),← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : i=j
  · subst j
    simp [efaHead,h0]
  have h' : j.val ≠ i.val := fun h => he (Fin.ext h.symm)
  simp [efaHead,Ne.symm he,show j.val < i.val+1 ↔ j.val < i.val by omega]

lemma efa_hist_decode {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {i : Fin n}
    (h : efaHist t P i) :
    ∃ T : (Fin n → ℝ) → ℕ, ∀ x∈P,T (efaHead i.val x) = t (x i) := by
  have he (y : Fin n → ℝ) : ∃ a : ℕ, ∀ x∈P,efaHead i.val x=y → a=t (x i) := by
    by_cases h' : y∈P.image (efaHead i.val)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
      refine ⟨t (x i),fun z hz he => h x hx z hz ?_⟩
      intro j hj
      simpa [efaHead,(show j.val < i.val from hj)] using congrFun he.symm j
    exact ⟨0,fun x hx hh => False.elim (h' (mem_image.mpr ⟨_,hx,hh⟩))⟩
  choose T hT using he
  exact ⟨T,fun x hx => hT _ x hx rfl⟩

end EPAdaptHead

section EPAdaptCharge
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}

noncomputable def efaGroup (X : Finset α) (t : α → ℕ) (j : ℕ) := X.filter (fun x => t x = j)

noncomputable def efaCharge (X : Finset α) (b : α → G) (t : α → ℕ) :=
  ∑ j ∈ X.image t,efaSq (efaBook (efaGroup X t j) b)

lemma efa_charge_pos (X : Finset α) (b : α → G) (t : α → ℕ) :
    efaPos (efaCharge X b t) := efaPos.sum (fun _ _ => (efa_book_pos _ _).sq)

lemma efa_charge_rev (X : Finset α) (b : α → G) (t : α → ℕ) :
    efaRev G (efaCharge X b t) = efaCharge X b t := by
  simp only [efaCharge,map_sum,efa_rev_sq]

lemma efa_charge_const (X : Finset α) (b : α → G) :
    efaCharge X b (fun _ => 0) = efaSq (efaBook X b) := by
  by_cases hn : X.Nonempty
  · simp [efaCharge,efaGroup,image_const hn]
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp [efaCharge,efaBook,efaSq]

lemma efa_charge_test (hw : efaTest w) (X : Finset α) (b : α → G) (t : α → ℕ) :
    efaTest (efaCharge X b t*w) := hw.sum (fun _ _ => efa_book_pos _ _)

lemma efa_fiber_sum (b : α → G) {t : α → ℕ} {I : Finset ℕ}
    (h : ∀ x∈X,t x ∈ I) :
    (∑ j∈I,efaBook (efaGroup X t j) b) = efaBook X b :=
  sum_fiberwise_of_maps_to h _

lemma efa_exposure (hw : efaTest w) (h0 : a₀ 0=0)
    (hs : |s l|=1) (hp : ∀ x∈P,x l ∈ R) (ht : efaHist t P l) :
    efaAt (efaSq (efaBook (P.image (efaHead (l.val+1))) (efaGather a₀ s))*w) ≤
      efaAt (efaSq (efaBook (P.image (efaHead l.val)) (efaGather a₀ s)) *
        (efaCharge R a₀ t*w)) := by
  obtain ⟨T,hT⟩ := efa_hist_decode ht
  let S := P.image (efaHead (l.val+1))
  let V := P.image (efaHead l.val)
  let A := fun j => efaBook (efaGroup V T j) (efaGather a₀ s)
  let F := fun j => efaBook (efaGroup R t j) (fun x => s l • a₀ x)
  have he : ∀ x∈V,T x ∈ R.image t := by
    intro x h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x l,hp _ hx,(hT x hx).symm⟩
  have he' : ∀ x∈S,t (x l) ∈ R.image t := by
    intro x h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [efa_head_self]
    exact mem_image_of_mem _ (hp _ hx)
  have h₁ : efaLE (efaBook S (efaGather a₀ s)) (∑ j∈R.image t,A j * F j) := by
    rw [← efa_fiber_sum _ (t:=fun x => t (x l)) he']
    apply efaLE.sum
    intro j _
    unfold A F
    rw [← efa_book_product]
    refine efa_book_inj (fun x => (efaHead l.val x,x l)) ((efa_head_inj P l).mono
      (filter_subset _ _)) ?_ ?_
    · intro x hx
      obtain ⟨hh,hj⟩ := mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
      simp only [efa_head_self] at hj
      rw [efa_head_prev,efa_head_self]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hy,(hT _ hy).trans hj⟩,
        mem_filter.mpr ⟨hp y hy,hj⟩⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      rw [efa_head_prev,efa_head_self]
      exact efa_head_sum h0 _ _ _
  have h₂ : (∑ j∈R.image t,A j) = efaBook V (efaGather a₀ s) := efa_fiber_sum _ he
  have h₃ : (∑ j∈R.image t,efaSq (F j)) = efaCharge R a₀ t :=
    sum_congr rfl fun _ _ => efa_book_sign _ _ hs
  have hh := efa_contract (S:=R.image t) (A:=A) (F:=F) hw
    (fun _ _ => efa_book_pos _ _) (fun _ _ => efa_book_pos _ _)
  rw [h₂,h₃] at hh
  exact ((h₁.sq (efa_book_pos _ _)).mul_right hw.1).at_zero.trans hh

end EPAdaptCharge

section EPAdaptPrefix
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}

lemma efa_prefix_aux (τ : Fin n → ℝ → ℕ) (h0 : a₀ 0=0)
    (hs : ∀ i,|s i|=1) (hp : ∀ x∈P,∀ i,x i ∈ R) (ht : ∀ i,efaHist (τ i) P i)
    (hj : j ≤ n) (hw : efaTest w) :
    efaAt (efaSq (efaBook (P.image (efaHead j)) (efaGather a₀ s))*w) ≤
      efaAt ((∏ i ∈ univ.filter (fun i : Fin n => i.val < j),efaCharge R a₀ (τ i))*w) := by
  induction j generalizing w with
  | zero =>
    have h : P.image (efaHead 0) ⊆ {0} := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_singleton.mpr (by funext i; simp [efaHead])
    have hh := (((efa_book_mono h (efaGather a₀ s)).sq
      (efa_book_pos _ _)).mul_right hw.1).at_zero
    have eq₀ : efaBook {0} (efaGather a₀ s) = efaDot (efaGather a₀ s 0) := by rw [efaBook,sum_singleton]
    rw [eq₀,efa_dot_sq] at hh
    simpa using hh
  | succ j ih =>
    let l : Fin n := ⟨j,hj⟩
    have hh := efa_exposure (s:=s) hw h0 (hs l) (fun x hx => hp x hx l) (ht l)
    have he : univ.filter (fun i : Fin n => i.val < j+1) =
        insert l (univ.filter (fun i : Fin n => i.val < j)) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,show l.val=j from rfl]
      omega
    rw [he,prod_insert (by simp [l]),mul_comm (efaCharge R a₀ (τ l)), mul_assoc]
    exact hh.trans (ih (by omega) (efa_charge_test hw R a₀ (τ l)))

lemma efa_prefix (τ : Fin n → ℝ → ℕ) (h0 : a₀ 0=0)
    (hs : ∀ i,|s i|=1) (hp : ∀ x∈P,∀ i,x i ∈ R) (ht : ∀ i,efaHist (τ i) P i) :
    efaAt (efaSq (efaBook P (efaGather a₀ s))) ≤
      efaAt (∏ i,efaCharge R a₀ (τ i)) := by
  have hh := efa_prefix_aux τ h0 hs hp ht le_rfl efaTest.one
  have he : @efaHead n n = id := funext efa_head_done
  simpa [he] using hh

end EPAdaptPrefix

section EPAdaptGain
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}

noncomputable def efaVolume (n : ℕ) (R : Finset ℝ) (a₀ : ℝ → G) (t : ℝ → ℕ) :=
  ∑ j∈R.image t,efaGram n (efaGroup R t j) a₀

lemma efa_volume_nn (n : ℕ) (R : Finset ℝ) (a₀ : ℝ → G) (t : ℝ → ℕ) :
    0 ≤ efaVolume n R a₀ t := sum_nonneg (fun _ _ => efa_gram_nn _ _ _)

lemma efa_charge_norm (hn : n=2^q) (R : Finset ℝ) (a₀ : ℝ → G) (t : ℝ → ℕ) :
    efaAt (efaCharge R a₀ t ^ n) ≤ efaVolume n R a₀ t ^ n := by
  refine efa_minkowski hn (fun i _ => ⟨(efa_book_pos _ _).sq,efa_rev_sq _,
    efa_gram_nn _ _ _,?_⟩)
  rw [efa_gram_pow (by rw [hn]; positivity)]
  exact le_rfl

lemma efa_prefix_gain (hn : n=2^q) (h0 : a₀ 0=0)
    (hs : ∀ i,|s i|=1) (hp : ∀ x∈P,∀ i,x i ∈ R) (ht : ∀ i∈J,efaHist t P i) :
    efaAt (efaSq (efaBook P (efaGather a₀ s))) ≤
      efaVolume n R a₀ t ^ J.card * efaGram n R a₀ ^ (n-J.card) := by
  let τ : Fin n → ℝ → ℕ := fun i => if i∈J then t else fun _ => 0
  let D := fun i => if i∈J then efaVolume n R a₀ t else efaGram n R a₀
  have ht' (i : Fin n) : efaHist (τ i) P i := by
    by_cases h : i∈J
    · simpa only [τ,ite_eq_left h] using ht i h
    · simp [τ,efaHist,h]
  apply (efa_prefix τ h0 hs hp ht').trans
  have hd : (∏ i,D i) = efaVolume n R a₀ t ^ J.card * efaGram n R a₀ ^ (n-J.card) := by
    have hh : (∏ i∈J,D i) = ∏ _i∈J,efaVolume n R a₀ t :=
      prod_congr rfl fun i hi => ite_eq_left hi
    have hv : (∏ i∈univ\J,D i) = ∏ _i∈univ\J,efaGram n R a₀ :=
      prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
    rw [← prod_sdiff (subset_univ J),hh,hv]
    simp [mul_comm,card_sdiff_of_subset (subset_univ J)]
  rw [← hd]
  refine efa_holder q (by simpa using hn) (fun i _ => ⟨efa_charge_pos _ _ _,efa_charge_rev _ _ _,?_⟩)
  rw [← hn]
  by_cases hi : i∈J
  · simp only [τ,D,ite_eq_left hi]
    exact ⟨efa_volume_nn _ _ _ _,efa_charge_norm hn _ _ _⟩
  simp only [τ,D,ite_eq_right hi,efa_charge_const,efa_gram_pow (show 0<n by rw [hn]; positivity)]
  exact ⟨efa_gram_nn _ _ _,le_rfl⟩

lemma efa_digit_gain (ha : 0 ≤ a) (hab : a ≤ b) (hi : i ≤ n) (hj : n ≤ 2*i) :
    (a^i*b^(n-i))^2 ≤ a^n*b^n := by
  have hb : 0 ≤ b := ha.trans hab
  rw [mul_pow,← pow_mul,← pow_mul]
  calc
    _ = a^n*a^(2*i-n)*b^((n-i)*2) := by rw [← pow_add]; congr 2; omega
    _ ≤ a^n*b^(2*i-n)*b^((n-i)*2) := by gcongr
    _ = a^n*b^n := by rw [mul_assoc,← pow_add];congr 2;omega

lemma efa_record_gain (hn : n=2^q) (h0 : a₀ 0=0)
    (hs : ∀ i,|s i|=1) (hp : ∀ x∈P,∀ i,x i ∈ R) (ht : ∀ i∈J,efaHist t P i)
    (hj : n ≤ 2*J.card) (hv : efaVolume n R a₀ t ≤ efaGram n R a₀) :
    efaAt (efaSq (efaBook P (efaGather a₀ s))) ^ 2 ≤
      efaVolume n R a₀ t ^ n * efaMoment n R a₀ := by
  rw [← efa_gram_pow (show 0<n by rw [hn]; positivity)]
  exact (pow_le_pow_left₀ (efa_sq_nn _) (efa_prefix_gain hn h0 hs hp ht) _).trans
    (efa_digit_gain (efa_volume_nn _ _ _ _) hv (by simpa using card_le_univ J) hj)

end EPAdaptGain

section EPAdaptSplit
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}

def efaLeft (σ : Equiv.Perm (Fin (n+n))) (x : Fin (n+n) → α) (i : Fin n) :=
  x (σ (Fin.castAdd n i))

def efaRight (σ : Equiv.Perm (Fin (n+n))) (x : Fin (n+n) → α) (i : Fin n) :=
  x (σ (Fin.natAdd n i))

lemma efa_split_inj (σ : Equiv.Perm (Fin (n+n))) :
    Function.Injective (fun x : Fin (n+n) → α => (efaLeft σ x,efaRight σ x)) := by
  intro x y he
  have hh := Prod.mk.inj he
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact Fin.addCases (motive:=fun j => x (σ j)=y (σ j)) (fun l => congrFun hh.1 l)
    (fun l => congrFun hh.2 l) j

lemma efa_split_sum (σ : Equiv.Perm (Fin (n+n))) (x : Fin (n+n) → α)
    (b : α → G) (s : Fin (n+n) → ℤ) :
    efaGather b s x = efaGather b (efaLeft σ s) (efaLeft σ x) +
      efaGather b (efaRight σ s) (efaRight σ x) := by
  unfold efaGather
  rw [← Equiv.sum_comp σ (fun i => s i • b (x i)),Fin.sum_univ_add]
  rfl

lemma efa_split (σ : Equiv.Perm (Fin (n+n)))
    (hu : U ⊆ efBox (fun _ => R)) (hz : ∀ x∈U,efaGather a₀ (efaSign n) x = 0) :
    (U.card:ℝ)^2 ≤
      efaAt (efaSq (efaBook (U.image (efaLeft σ)) (efaGather a₀ (efaLeft σ (efaSign n))))) *
      efaMoment n R a₀ := by
  let A := efaBook (U.image (efaLeft σ)) (efaGather a₀ (efaLeft σ (efaSign n)))
  let C := efaBook (efBox (fun _ : Fin n => R)) (efaGather a₀ (efaRight σ (efaSign n)))
  have hh : efaLE (efaBook U (efaGather a₀ (efaSign n))) (A*C) := by
    unfold A C
    rw [← efa_book_product]
    refine efa_book_inj (fun x : Fin (n+n) → ℝ => (efaLeft σ x,efaRight σ x))
      (efa_split_inj (α:=ℝ) σ).injOn ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,efBox.mem.mpr (fun i =>
        efBox.mem.mp (hu hx) (σ (Fin.natAdd n i)))⟩
    · intro x _
      exact efa_split_sum σ x a₀ (efaSign n)
  have he : efaAt (efaBook U (efaGather a₀ (efaSign n))) = (U.card:ℝ) := by
    rw [efaAt,efa_book_coeff,filter_true_of_mem hz]
  have hl := hh.at_zero
  rw [he] at hl
  have hcs := efa_cs A C
  have hC : efaSq C = efaSq (efaBook R a₀)^n :=
    efa_gather_sq _ _ _ (fun i => efa_sign_abs _ _)
  rw [hC] at hcs
  exact (pow_le_pow_left₀ (by positivity) hl 2).trans hcs

lemma efa_record_count (hn : n=2^q) (h0 : a₀ 0=0)
    (h : efaRecord n t T) (hut : U ⊆ T)
    (hu : U ⊆ efBox (fun _ => R)) (hz : ∀ x∈U,efaGather a₀ (efaSign n) x = 0)
    (hv : efaVolume n R a₀ t ≤ efaGram n R a₀) :
    (U.card:ℝ)^4 ≤ efaMoment n R a₀ ^ 3 * efaVolume n R a₀ t ^ n := by
  obtain ⟨σ,J,hj,ht⟩ := h
  have hs : ∀ i, |efaLeft σ (efaSign n) i|=1 := fun i => efa_sign_abs _ _
  have hp : ∀ x∈U.image (efaLeft σ),∀ i,x i ∈ R := by
    intro x hx i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact efBox.mem.mp (hu hy) _
  have hτ : ∀ i∈J,efaHist t (U.image (efaLeft σ)) i := by
    intro i hi x hx y hy he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact ht i hi z (hut hz) w (hut hw) he
  have hh := efa_record_gain hn h0 hs hp hτ hj hv
  rw [show (4:ℕ)=2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) (efa_split σ hu hz) 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (by ring_nf;exact le_rfl)

end EPAdaptSplit

section EPAdaptMenu
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}

lemma efa_largest_cover [DecidableEq α] {I : Finset (Finset α)} (hx : X.Nonempty) (hi : X⊆I.biUnion id)
    (hc : (I.card:ℝ) ≤ Real.exp H) :
    0 ≤ H ∧ ∃ T∈I,(X.card:ℝ) ≤ Real.exp H * (X ∩ T).card := by
  have hn : I.Nonempty := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨T,ht,_⟩ := mem_biUnion.mp (hi hx)
    exact ⟨_,ht⟩
  refine ⟨?_,?_⟩
  · have hh := (show (1:ℝ) ≤ I.card by exact_mod_cast card_pos.mpr hn).trans hc
    exact Real.exp_le_exp.mp (by simpa using hh : Real.exp 0 ≤ Real.exp H)
  obtain ⟨T,ht,hm⟩ := exists_max_image I (fun T => (X∩T).card) hn
  refine ⟨T,ht,?_⟩
  have hsub : X ⊆ I.biUnion (fun T => X ∩ T) := by
    intro x h
    obtain ⟨V,hV,h'⟩ := mem_biUnion.mp (hi h)
    exact mem_biUnion.mpr ⟨_,hV,mem_inter.mpr ⟨h,h'⟩⟩
  have hh : X.card ≤ I.card * (X ∩ T).card := by
    apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    simpa using sum_le_sum hm
  exact (show (X.card:ℝ) ≤ I.card * ((X ∩ T).card:ℝ) by exact_mod_cast hh).trans
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

lemma efa_old_zero (B : Finset ℕ) (u : ℕ) : efaOld B u 0 = 0 := by
  funext b
  simp [efaOld,epfRound]
  norm_num

lemma efa_gain_numeric (ha : 0 ≤ a) (_hb : 0 ≤ b) (he : a^n=E) (hh : 0 ≤ H)
    (hp : 0 < E) (hm : E ≤ Real.exp H*c)
    (hk : b ≤ a → c^4 ≤ E^3*b^n) : E ≤ Real.exp H ^ 4 * b ^ n := by
  rcases le_total a b with h|h
  · have hv := pow_le_pow_left₀ ha h n
    rw [he] at hv
    exact hv.trans (le_mul_of_one_le_left (hp.le.trans hv)
      (one_le_pow₀ (Real.one_le_exp hh)))
  have hc' := pow_le_pow_left₀ hp.le hm 4
  rw [mul_pow] at hc'
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  calc
    _ = E^4 := by ring
    _ ≤ _ := hc'
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hk h) (by positivity : 0 ≤ Real.exp H ^ 4)).trans
      (by rw [mul_left_comm])

lemma efa_cover_aux (hn : n=2^q) (h0 : a₀ 0=0)
    (hu : U ⊆ efBox (fun _ => R)) (hz : ∀ x∈U,efaGather a₀ (efaSign n) x = 0)
    (he : (U.card:ℝ)=efaMoment n R a₀)
    {I : Finset (Finset (Fin (n+n) → ℝ))} (hi : (I.card:ℝ) ≤ Real.exp H)
    (hr : ∀ T∈I,efaRecord n t T) (hs : U ⊆ I.biUnion id)
    (hp : 0 < efaMoment n R a₀) :
    0 ≤ H ∧ efaMoment n R a₀ ≤ Real.exp H ^ 4 * efaVolume n R a₀ t ^ n := by
  have hx : U.Nonempty := by
    rw [← he] at hp
    exact card_pos.mp (by exact_mod_cast hp)
  obtain ⟨hh,T,ht,hm⟩ := efa_largest_cover (X:=U) (I:=I) hx hs hi
  refine ⟨hh,?_⟩
  have hp' := he.symm.le.trans hm
  have hn' : 0 < n := by rw [hn]; positivity
  refine efa_gain_numeric (efa_gram_nn n R a₀) (efa_volume_nn n R a₀ t)
    (efa_gram_pow hn' R a₀) hh hp hp' ?_
  intro h
  exact efa_record_count (U:=U ∩ T) (T:=T) (R:=R) (t:=t) hn h0 (hr T ht) inter_subset_right
    (inter_subset_left.trans hu) (fun x hx => hz x (mem_inter.mp hx).1) h

lemma efa_cover_gain (hn : n=2^q) (hc : efaCover B n u R t H)
    (hp : 0 < efaMoment n R (efaOld B u)) :
    0 ≤ H ∧ efaMoment n R (efaOld B u) ≤
      Real.exp H ^ 4 * efaVolume n R (efaOld B u) t ^ n := by
  obtain ⟨I,hi,hr,hs⟩ := hc
  refine efa_cover_aux hn (efa_old_zero B u) ?_ ?_ (efa_zero_count B n u R) hi hr hs hp
  · exact filter_subset _ _
  · rw [← efa_sum_gather]
    exact fun _ hx => (mem_filter.mp hx).2

lemma efa_cover_root (hn : n=2^q) (hc : efaCover B n u R t H)
    (hp : 0 < efaMoment n R (efaOld B u)) :
    0 ≤ H ∧ efaGram n R (efaOld B u) ≤
      Real.exp (4*H/n) * efaVolume n R (efaOld B u) t := by
  obtain ⟨h,hg⟩ := efa_cover_gain hn hc hp
  have hn' : 0 < n := by rw [hn]; positivity
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  refine ⟨h,le_of_pow_le_pow_left₀ hn'.ne'
    (mul_nonneg (Real.exp_pos _).le (efa_volume_nn _ _ _ _)) ?_⟩
  rw [mul_pow,← Real.exp_nat_mul,show (n:ℝ)*(4*H/n)=4*H by field_simp,efa_gram_pow hn']
  simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using hg

end EPAdaptMenu

section EPAdaptAppend
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}

lemma efa_fiber_card [DecidableEq β] (t : α → β) (X : Finset α) :
    (∑ j∈X.image t,((X.filter (fun x => t x = j)).card:ℝ)) = X.card := by
  simpa using sum_fiberwise_of_maps_to
    (show ∀ x∈X,t x ∈ X.image t from fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℝ))

lemma efa_filter_card {p q : α → Prop} (dp : DecidablePred p) (dq : DecidablePred q)
    (h : X⊆Y) (h' : ∀ x,p x → q x) :
    ((@Finset.filter α p dp X).card:ℝ) ≤ (@Finset.filter α q dq Y).card :=
  Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨h (mem_filter.mp hx).1,h' x (mem_filter.mp hx).2⟩)

lemma efa_image_count [DecidableEq G] {V : Finset (Fin (n+n) → α)} (b : α → G)
    (hu : V ⊆ efBox (fun _ => X))
    (hi : ((V.image (efaGather b (efaSign n))).card:ℝ) ≤ H) :
    (V.card:ℝ) ≤ H * efaMoment n X b := by
  let d := efaGather b (efaSign n)
  rw [← efa_fiber_card d V]
  calc
    _ ≤ ∑ _j∈V.image d,efaMoment n X b := by
      refine sum_le_sum (fun j _ => ?_)
      refine le_trans ?_ (efa_count_max X b n j)
      exact efa_filter_card _ _ hu (fun _ hx => hx)
    _ = ((V.image d).card:ℝ) * efaMoment n X b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (efa_moment_nn _ _ _)

lemma efa_root_bound (hn : 0 < n) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : a^n ≤ Real.exp H * b^n) : a ≤ Real.exp (H/n) * b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,show (n:ℝ)*(H/n)=H by field_simp]
  exact hh

lemma efa_append (hn : 0 < n) (h : efaAppend B n u v R H) :
    efaGram n R (efaOld B u) ≤ Real.exp (H/n) * efaGram n R (efaOld B v) := by
  refine efa_root_bound hn (efa_gram_nn _ _ _) (efa_gram_nn _ _ _) ?_
  rw [efa_gram_pow hn,efa_gram_pow hn,← efa_zero_count]
  rw [efaAppend,efa_sum_gather] at h
  exact efa_image_count (efaOld B v) (filter_subset _ _) h

end EPAdaptAppend

section EPAdaptGram
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}

lemma efa_gram_mono (n : ℕ) (b : α → G) (h : X ⊆ Y) :
    efaGram n X b ≤ efaGram n Y b := by
  refine Real.rpow_le_rpow (efa_moment_nn _ _ _) ?_ (by positivity)
  rw [efa_moment_count,efa_moment_count]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ fun x hx =>
    efBox.mem.mpr (fun i => h (efBox.mem.mp hx i))))

lemma efa_gram_top (hn : 0 < n) (X : Finset α) (b : α → G) :
    efaGram n X b ≤ (X.card:ℝ)^2 := by
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [efa_gram_pow hn,efa_moment_count,← pow_mul,two_mul]
  have h := efBox.const (ι:=Fin (n+n)) X
  rw [Fintype.card_fin] at h
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h.le

lemma efa_gram_step (hn : 0 < n) (X : Finset α) (b : α → G) :
    efaGram n X b ≤ efaGram (n*2) X b := by
  have hn' := Nat.mul_pos hn (show 0<2 by decide)
  apply le_of_pow_le_pow_left₀ hn'.ne' (efa_gram_nn _ _ _)
  rw [efa_gram_pow hn',pow_mul,efa_gram_pow hn]
  exact efa_double _ _

lemma efa_gram_raise (h : q ≤ M) (X : Finset α) (b : α → G) :
    efaGram (2^q) X b ≤ efaGram (2^M) X b := by
  induction M, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => rw [pow_succ];exact ih.trans (efa_gram_step (by positivity) X b)

lemma efa_root_cancel (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a ≤ b^2) :
    a ≤ b*Real.sqrt a := by
  rw [← Real.sq_sqrt ha,sq,Real.sqrt_mul_self (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨hb,hh⟩) (Real.sqrt_nonneg _)

lemma efa_path_start (hn : 0 < n) (X : Finset α) (b : α → G) (he : 0 ≤ E) :
    efaGram n X b ≤ Real.exp (5*E/n) * (X.card:ℝ)*Real.sqrt (efaGram n X b) := by
  apply (efa_root_cancel (efa_gram_nn _ _ _) (Nat.cast_nonneg _) (efa_gram_top hn X b)).trans
  gcongr
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp (by positivity))

end EPAdaptGram

section EPAdaptTree
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}

lemma efa_budget_mul (hh : H+K ≤ E) (_ha : 0 ≤ a) (hd : 0 ≤ d)
    (hag : a ≤ Real.exp (H/n)*b)
    (hbg : b ≤ Real.exp (5*K/n) * c * d) (hc : 0 ≤ c) :
    Real.exp (4*H/n) * a ≤ Real.exp (5*E/n) * c * d := by
  calc
    _ ≤ Real.exp (4*H/n) * (Real.exp (H/n) * (Real.exp (5*K/n)*c*d)) := by
      exact mul_le_mul_of_nonneg_left (hag.trans (mul_le_mul_of_nonneg_left hbg
        (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (5*(H+K)/n)*c*d := by
      rw [show 5*(H+K)/(n:ℝ)=4*H/n+H/n+5*K/n by ring,Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := by gcongr

lemma efa_path_bound (hn : n=2^q) (hx : efaPath B v n M u R E) :
    efaGram n R (efaOld B u) ≤
      Real.exp (5*E/n) * (R.card:ℝ) * Real.sqrt (efaGram n R (efaOld B v)) := by
  have hn' : 0 < n := by rw [hn]; positivity
  induction M generalizing u R E with
  | zero =>
    rw [efaPath] at hx
    rw [hx.1]
    exact efa_path_start hn' _ _ hx.2
  | succ m ih =>
    rw [efaPath] at hx
    obtain ⟨t,a,H,Q,hm,hq⟩ := hx
    by_cases hp : 0 < efaMoment n R (efaOld B u)
    · have h := (efa_cover_root hn hm hp).2
      apply h.trans
      rw [efaVolume,mul_sum,← efa_fiber_card t R,mul_sum,sum_mul]
      refine sum_le_sum (fun j hj => ?_)
      obtain ⟨h₁,h₂,h₃⟩ := hq j hj
      refine efa_budget_mul h₁ (efa_gram_nn _ _ _) (Real.sqrt_nonneg _)
        (efa_append hn' h₂) ?_ (Nat.cast_nonneg _)
      apply (ih h₃).trans
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (efa_gram_mono _ _
        (filter_subset _ _))) (by positivity)
    have he := (le_of_not_gt hp).antisymm (efa_moment_nn _ _ _)
    have h₀ : efaGram n R (efaOld B u) = 0 := by
      unfold efaGram
      rw [he,Real.zero_rpow (by positivity)]
    rw [h₀]
    positivity

end EPAdaptTree

section EPAdaptRound
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}
variable {p : ℕ → ℕ → ℝ} {Q : ℕ} {x : Fin (n+n) → ℝ}

noncomputable def efaAngle (x : Fin (n+n) → ℝ) :=
  ∑ i,(efaSign n i:ℝ) * x i

lemma efa_sign_real (n : ℕ) (i : Fin (n+n)) : |(efaSign n i:ℝ)|=1 := by
  exact_mod_cast efa_sign_abs n i

lemma efa_round_err (B : Finset ℕ) (u : ℕ) (x : Fin (n+n) → ℝ) (b : B) :
    |(epfQ b u:ℝ) * efaAngle x - efaSum B n u x b| ≤ n := by
  rw [efaAngle,mul_sum,efaSum,Int.cast_sum,← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n+n),(1:ℝ)/2 := by
      refine sum_le_sum (fun i _ => ?_)
      rw [Int.cast_mul,efaOld,show (epfQ b u:ℝ) * (efaSign n i * x i) =
        efaSign n i * ((epfQ b u:ℝ)*x i) by ring,← mul_sub,abs_mul,efa_sign_real,one_mul]
      exact epfRound_err _
    _ = _ := by simp;ring

lemma efa_angle_first (hu : x ∈ efBox (fun _ => R)) (hx : ∀ y∈R,|y| * 2^u ≤ A) :
    (2:ℝ)^u * |efaAngle x| ≤ (n+n:ℝ)*A := by
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (2:ℝ)^u)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _i : Fin (n+n),A := by
      refine sum_le_sum (fun i _ => ?_)
      rw [abs_mul,efa_sign_real,one_mul,mul_comm]
      exact hx _ (efBox.mem.mp hu i)
    _ = _ := by simp

lemma efa_angle_last (hb : epfModel B p) (hz : efaSum B n v x = 0) :
    (2:ℝ)^v * |efaAngle x| ≤ n := by
  have hn : B.Nonempty := by
    by_contra h
    have hg := hb.gcd
    rw [not_nonempty_iff_eq_empty.mp h] at hg
    simp at hg
  obtain ⟨b,hb'⟩ := hn
  have he := efa_round_err B v x ⟨b,hb'⟩
  rw [hz,Pi.zero_apply,Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he
  exact (mul_le_mul_of_nonneg_right (epfQ_ge_real (hb.radix _ hb') v) (abs_nonneg _)).trans he

lemma efa_angle_close (hb : epfModel B p) {f : Fin (2^Q+2^Q) → ℝ}
    (hz : efaSum B (2^Q) (v+Q) f = 0) :
    efClose (efaSign (2^Q)) v f := by
  have h := efa_angle_last hb hz
  rw [pow_add,mul_right_comm,Nat.cast_pow,Nat.cast_ofNat] at h
  exact le_of_mul_le_mul_right (show (2:ℝ)^v * |efaAngle f| * 2^Q ≤ 1 * 2^Q by
    rwa [one_mul]) (by positivity)

end EPAdaptRound

section EPAdaptBox
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}
variable {p : ℕ → ℕ → ℝ} {Q : ℕ} {x : Fin (n+n) → ℝ}

lemma efa_label_limit (hb : epfModel B p) (L : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n u : ℕ}, n ≤ N → ∀ V : Finset (Fin (n+n) → ℝ),
      (∀ x∈V,(2:ℝ)^u * |efaAngle x| ≤ L) →
      ((V.image (efaSum B n u)).card:ℝ) ≤ Real.exp C := by
  let K := fun b : B => ⌈(b.val:ℝ)*L+N⌉
  let D := efBox (fun b => Icc (-(K b)) (K b))
  refine ⟨D.card,Nat.cast_nonneg _,?_⟩
  intro n u hn V hv
  have hh : V.image (efaSum B n u) ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine efBox.mem.mpr (fun b => mem_Icc.mpr ?_)
    have hl := (mul_le_mul_of_nonneg_right
      (epfQ_lt_real (hb.radix _ b.2) u).le (abs_nonneg (efaAngle x)))
    rw [mul_assoc] at hl
    have hu := hl.trans (mul_le_mul_of_nonneg_left (hv _ hx) (Nat.cast_nonneg _))
    have he := efa_round_err B u x b
    have ht : |(efaSum B n u x b:ℝ)| ≤ (b.val:ℝ)*L+N := by
      have hw := abs_sub_le (0:ℝ) ((epfQ b u:ℝ)*efaAngle x) (efaSum B n u x b)
      rw [zero_sub,zero_sub,abs_neg,abs_neg,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ epfQ b u from Nat.cast_nonneg _)] at hw
      exact hw.trans (add_le_add hu (he.trans (Nat.cast_le.mpr hn)))
    have h' : |efaSum B n u x b| ≤ K b := by
      exact_mod_cast (show |(efaSum B n u x b:ℝ)| ≤ (K b:ℝ) from ht.trans (Int.le_ceil _))
    exact abs_le.mp h'
  exact (Nat.cast_le.mpr (card_le_card hh)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma efa_initial_limit (hb : epfModel B p) (hA : 1 ≤ A) (Q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n u : ℕ}, 0 < n → n ≤ 2^Q → ∀ R : Finset ℝ,
      (∀ x∈R,|x| * 2^u ≤ A) →
      (R.card:ℝ)^2 ≤ Real.exp C * efaGram n R (efaOld B u) := by
  obtain ⟨C,hC,h⟩ := efa_label_limit hb (((2:ℝ)^Q + 2^Q)*A) (2^Q)
  refine ⟨C,hC,?_⟩
  intro n u hn hn' R hr
  have h' := h (u:=u) hn' (efBox (fun _ => R)) (by
    intro x hx
    apply (efa_angle_first hx hr).trans
    have h₀ : (n:ℝ) ≤ 2^Q := by exact_mod_cast hn'
    gcongr)
  rw [efa_sum_gather] at h'
  have he := efa_image_count (efaOld B u) Subset.rfl h'
  rw [efBox.const,Fintype.card_fin,← two_mul,pow_mul] at he
  rw [← efa_gram_pow hn] at he
  refine (efa_root_bound hn (sq_nonneg _) (efa_gram_nn _ _ _) he).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_self hC (by exact_mod_cast hn : (1:ℝ) ≤ n))) (efa_gram_nn _ _ _)

lemma efa_terminal_limit (hb : epfModel B p) (Q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n v : ℕ}, 0 < n → n ≤ 2^Q → ∀ R : Finset ℝ,
      efaGram n R (efaOld B v) ≤ Real.exp C * efaGram n R (efaOld B (v+Q)) := by
  obtain ⟨C,hC,h⟩ := efa_label_limit hb ((2:ℝ)^Q * 2^Q) (2^Q)
  refine ⟨C,hC,?_⟩
  intro n v hn hn' R
  have ha : efaAppend B n v (v+Q) R C := by
    refine h hn' _ (fun x hx => ?_)
    rw [pow_add,mul_comm ((2:ℝ)^v),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((efa_angle_last hb (mem_filter.mp hx).2).trans
      (by exact_mod_cast hn')) (by positivity)
  exact (efa_append hn ha).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_self hC (by exact_mod_cast hn : (1:ℝ) ≤ n))) (efa_gram_nn _ _ _))

end EPAdaptBox

section EPAdaptBudget
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}
variable {p : ℕ → ℕ → ℝ} {Q : ℕ} {x : Fin (n+n) → ℝ}

lemma efa_budget_numeric {y z e f : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx : y ≤ z*Real.exp θ) (ht : 0 ≤ e)
    (h₁ : z^2 ≤ Real.exp H * b)
    (h₂ : b ≤ Real.exp (5*θ)*z*Real.sqrt e)
    (h₃ : e ≤ Real.exp K * f)
    (hf : 0 ≤ f)
    (he : 12*θ+2*H+K ≤ 2*E) : y^2 ≤ Real.exp (2*E)*f := by
  rcases hz.eq_or_lt with hz|hz
  · rw [← hz,zero_mul] at hx
    rw [hx.antisymm hy,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have hh : z ≤ Real.exp (H+5*θ)*Real.sqrt e := by
    apply le_of_mul_le_mul_left _ hz
    rw [Real.exp_add]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos H).le]
  have hw : y ≤ Real.exp (H+6*θ)*Real.sqrt e := by
    refine hx.trans ((mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_)
    rw [show H+6*θ = H+5*θ+θ by ring,Real.exp_add _ θ]
    rw [mul_right_comm]
  apply (pow_le_pow_left₀ hy hw 2).trans
  rw [mul_pow,Real.sq_sqrt ht,← Real.exp_nat_mul,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [he])) hf

lemma efa_budget_final (hn : 0<n) (hx : R.Nonempty)
    (h : (R.card:ℝ)^2 ≤ Real.exp (2*E)*efaGram n R (efaOld B v)) :
    (efaZero B n v R).Nonempty ∧ (R.card:ℝ)^(n+n) ≤
      (efaZero B n v R).card * Real.exp E ^ (n+n) := by
  have hh := pow_le_pow_left₀ (sq_nonneg _) h n
  rw [← pow_mul,two_mul,mul_pow,efa_gram_pow hn,← efa_zero_count,
    ← Real.exp_nat_mul,mul_comm (Real.exp _)] at hh
  have h' : (R.card:ℝ)^(n+n) ≤ (efaZero B n v R).card * Real.exp E ^ (n+n) := by
    rw [← Real.exp_nat_mul,Nat.cast_add,show ((n:ℝ)+n)*E=(n:ℝ)*(2*E) by ring]
    exact hh
  refine ⟨?_,h'⟩
  have hr : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr hx
  have ht := (pow_pos hr _).trans_le h'
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at ht
  exact lt_irrefl _ ht

end EPAdaptBudget

section EPAdaptFinish
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type} [AddCommGroup G] {ι α β : Type} {n k i j q u v : ℕ}
    {X Y : Finset α} {S : Finset ι} {f g h w : efaPoly G}
    {a b c d : ℝ}
variable {P : Finset (Fin n → ℝ)} {t : ℝ → ℕ} {R : Finset ℝ} {a₀ : ℝ → G}
    {s : Fin n → ℤ} {l : Fin n} {J : Finset (Fin n)}
variable {B : Finset ℕ} {U T : Finset (Fin (n+n) → ℝ)}
    {σ : Equiv.Perm (Fin (n+n))}
variable {H K E A ε θ : ℝ} {M Z : ℕ} {Y₀ : Finset ℝ}
variable {p : ℕ → ℕ → ℝ} {Q : ℕ} {x : Fin (n+n) → ℝ}

lemma efa_combine (hn : n=2^q) (hq : q ≤ Q) (hy : Y₀ ⊆ R)
    (hy' : (R.card:ℝ) ≤ Y₀.card * Real.exp θ)
    (hi : (Y₀.card:ℝ)^2 ≤ Real.exp H * efaGram n Y₀ (efaOld B u))
    (ha : efaPath B v n M u Y₀ E) (he : E=θ*n)
    (ht : efaGram n Y₀ (efaOld B v) ≤
      Real.exp K * efaGram n Y₀ (efaOld B (v+Q)))
    (hk : 12*θ+2*H+K ≤ 2*A) :
    (R.card:ℝ)^2 ≤ Real.exp (2*A)*efaGram (2^Q) R (efaOld B (v+Q)) := by
  have hn' : 0 < (n:ℝ) := by rw [hn]; positivity
  have hg := efa_path_bound hn ha
  rw [he,show (5*(θ*n))/(n:ℝ)=5*θ by field_simp] at hg
  refine efa_budget_numeric (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hy' (efa_gram_nn _ _ _) hi hg ?_ (efa_gram_nn _ _ _) hk
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [hn]
  exact (efa_gram_raise hq _ _).trans (efa_gram_mono _ _ hy)

lemma efa_energy (hb : epfModel B p) (h : efaSetup B) : efEnergy B := by
  intro ε A hε hA
  let δ := ε/12
  obtain ⟨C,hC,Q,hh⟩ := h δ A (by dsimp [δ];positivity) hA
  obtain ⟨H,hH,hi⟩ := efa_initial_limit hb hA Q
  obtain ⟨K,hK,ht⟩ := efa_terminal_limit hb Q
  let F := max C ((2*H+K)/ε)
  have hc : 1 ≤ F := hC.trans (le_max_left _ _)
  let N := 2^Q
  have hn : 0 < N := by unfold N;positivity
  refine ⟨F,hc,N+N,by omega,?_⟩
  intro u v k hu hk X hx hx'
  have hf := ecLL_one (v-u)
  have hk' : F ≤ (k:ℝ) := (le_mul_of_one_le_right (zero_le_one.trans hc) hf).trans hk
  have hk'' : 2*H+K ≤ (k:ℝ)*ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hk')
  obtain ⟨q,hq,hq',Y,hy,hy',m,hg⟩ := hh u v k hu
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hf)).trans hk) X hx hx'
  have hn' : 0 < 2^q := by positivity
  have hq'' : 2^q ≤ 2^Q := Nat.pow_le_pow_right (by decide) hq'
  have hz : (X.card:ℝ)^2 ≤ Real.exp (2*(ε*k))*efaGram N X (efaOld B (v+Q)) := by
    refine efa_combine (n:=2^q) rfl hq' hy hy'
      (hi hn' hq'' Y (fun x hx => (hx' x (hy hx)).1)) hg ?_
      (ht hn' hq'' Y) ?_
    · push_cast
      ring
    · dsimp [δ]
      linarith only [hk'']
  obtain ⟨hr,hs⟩ := efa_budget_final hn hx hz
  exact ⟨efaZero B N (v+Q) X,efaSign N,filter_subset _ _,hr,efa_sign_abs N,
    fun _ hf => efa_angle_close hb (mem_filter.mp hf).2,hs⟩

end EPAdaptFinish

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

structure efsMeta where
  h : ℕ
  e : ℕ
  p : ℕ
  b : ℕ
  z : ℕ
  l : ℕ

noncomputable def efsQuota (S : Finset ℕ) (u j : ℕ) :=
  ((Ico (2^j/4) (2^j/2)).filter (fun i => ecAnn S u i)).card

def efsRich (S : Finset ℕ) (u t d b : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, u+2^(i+d) ≤ t + (t-u) →
    ∀ n : ℕ, ecRich S (t+2^i) (t+2^(i+d)) (2^i) n → n ≤ f i) ∧
    ∀ m : ℕ, ∑ i ∈ range m, f i ≤ (d+1)*b

def efsThin (S : Finset ℕ) (L g e : ℕ) : Prop :=
  ∃ V : Finset ℕ, V ⊆ S ∧ V.card ≤ e ∧
    ∀ i j : ℕ, g*((S \ V) ∩ Ico i j).card ≤ (j-i) + g*L

structure efsStage (B : Finset ℕ) (u v g d K L : ℕ) (X : Finset ℝ)
    (t : ℝ → ℕ) (M : efsMeta) : Prop where
  bounds : ∀ x ∈ X, u ≤ t x ∧ t x + M.l ≤ v
  fires : ∀ x ∈ X, t x < v → epfFires B x (t x)
  hidden : ∀ x ∈ X, (epfSupport B u (t x) x).card ≤ M.h
  thin : ∀ x ∈ X, efsThin (epfSupport B u (t x) x) L g M.e
  depth : ∀ x ∈ X, ecDepth v u - ecDepth v (t x) ≤ M.z
  paid : ∀ x ∈ X, ∀ m : ℕ, ((range m).filter (fun i =>
    u+2^i ≤ t x + (t x-u) ∧ ecAnn (insert v (epfSupport B u v x)) (t x) i)).card ≤ M.p
  rich : ∀ x ∈ X, efsRich (insert v (epfSupport B u v x)) u (t x) d M.b
  cap : ∀ x ∈ X, ∀ y ∈ X,
    min (Nat.log 2 (t x-u+1)) (K*(M.h+M.p+1)^2) =
    min (Nat.log 2 (t y-u+1)) (K*(M.h+M.p+1)^2)
  quota : ∀ x ∈ X, ∀ y ∈ X, ∀ j : ℕ, K*(M.h+M.p+1)^2 ≤ 2^j →
    u + 2^(2^j) ≤ t y + (t y-u) →
    efsQuota (epfSupport B u v x) u j < 2^(j/2)

def efsStages (B : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ ∃ C : ℝ, 1 ≤ C ∧
  ∀ q : ℕ, 1 ≤ q → ∃ g : ℕ, 1 ≤ g ∧
  ∀ L K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
  ∀ u v : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d K L X t M →
    ∃ H : ℝ, H ≤ ε*2^q*(M.h+M.p+M.b:ℝ) +
      C*2^q*M.e + C*(q+1)*M.l + K*(M.z+1:ℝ) ∧
      efaCover B (2^q) u X t H ∧
      ∀ j ∈ X.image t, efaAppend B (2^q) u (j+M.l) (X.filter (fun x => t x = j)) H

end

section EPFQuotaMedian
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

noncomputable def efqAnn (S : Finset ℕ) (u j : ℕ) :=
  (Ico (2^j/4) (2^j/2)).filter (fun i => ecAnn S u i)

lemma efq_median (S : Finset ℕ) (hS : ∀ i ∈ S, i < L) (hh : 2*H ≤ S.card) :
    ∃ r ≤ L, H ≤ (S.filter (fun i => i < r)).card ∧ H ≤ (S.filter (fun i => ¬i < r)).card := by
  let P (r : ℕ) := H ≤ (S.filter (fun i => i < r)).card
  have he : P L := by
    unfold P
    rw [filter_true_of_mem hS]
    omega
  have h : ∃ r, P r := ⟨L,he⟩
  let r := Nat.find h
  have h₀ : H ≤ (S.filter (fun i => i < r)).card := Nat.find_spec h
  refine ⟨r,Nat.find_min' h he,h₀,?_⟩
  have hr : (S.filter (fun i => i < r)).card ≤ H := by
    by_cases hz : r = 0
    · simp [hz]
    have h₁ : ¬ H ≤ (S.filter (fun i => i < r-1)).card :=
      Nat.find_min h (show r-1 < r by omega)
    have hsub : S.filter (fun i => i < r) ⊆ insert (r-1) (S.filter (fun i => i < r-1)) := by
      intro i hi
      obtain ⟨hS,hi⟩ := mem_filter.mp hi
      simp only [mem_insert,mem_filter]
      by_cases hh : i = r-1
      · exact Or.inl hh
      exact Or.inr ⟨hS,by omega⟩
    have hc := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  have hc := card_filter_add_card_filter_not (s:=S) (fun i => i < r)
  omega

lemma efq_count (h : ∀ i ∈ T, a ≤ i ∧ i < b ∧ ecAnn S u i) :
    T.card ≤ (S ∩ Ico (u+2^a) (u+2^b)).card := by
  have hh (i : ℕ) (hi : i ∈ T) := (h i hi).2.2
  unfold ecAnn at hh
  choose! y hy ha hb using hh
  have aux {i j : ℕ} (h : i < j) : 2*2^i ≤ 2^j := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  refine card_le_card_of_injOn y ?_ ?_
  · intro i hi
    obtain ⟨hl,hr,_⟩ := h i hi
    exact mem_inter.mpr ⟨hy i hi,mem_Ico.mpr
      ⟨(Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hl) u).trans (ha i hi),
        (hb i hi).trans_le (Nat.add_le_add_left (aux hr) _)⟩⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact False.elim ((hb i hi).not_ge ((Nat.add_le_add_left (aux hh) u).trans
        ((ha j hj).trans_eq he.symm)))
    · exact hh
    · exact False.elim ((hb j hj).not_ge ((Nat.add_le_add_left (aux hh) u).trans
        ((ha i hi).trans_eq he)))

end EPFQuotaMedian

section EPFQuotaOpen
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

def efqHalf (j : ℕ) := 2^(j/2)/2

def efqDeposit (S : Finset ℕ) (u j r : ℕ) : Prop :=
  r ≤ 2^j/2 ∧ efqHalf j ≤ (S ∩ Ico u (u+2^r)).card ∧
    efqHalf j ≤ (S ∩ Ico (u+2^r) (u+2^(2^j/2))).card

lemma efq_open (h : 2^(j/2) ≤ efsQuota S u j) : ∃ r, efqDeposit S u j r := by
  let T := efqAnn S u j
  have hh : 2*efqHalf j ≤ T.card := by
    change 2^(j/2) ≤ T.card at h
    unfold efqHalf
    omega
  have hL : ∀ i ∈ T, i < 2^j/2 := fun i hi => (mem_Ico.mp (mem_filter.mp hi).1).2
  obtain ⟨r,hr,h₀,h₁⟩ := efq_median T hL hh
  refine ⟨r,hr,?_,?_⟩
  · have hc : (T.filter (fun i => i < r)).card ≤ (S ∩ Ico (u+2^0) (u+2^r)).card := by
      apply efq_count
      intro i hi
      obtain ⟨ht,hi⟩ := mem_filter.mp hi
      exact ⟨Nat.zero_le _,hi,(mem_filter.mp ht).2⟩
    exact h₀.trans (hc.trans (card_le_card (inter_subset_inter Subset.rfl
      (Ico_subset_Ico (Nat.le_add_right _ _) le_rfl))))
  · refine h₁.trans (efq_count ?_)
    intro i hi
    obtain ⟨ht,hi⟩ := mem_filter.mp hi
    exact ⟨not_lt.mp hi,hL _ ht,(mem_filter.mp ht).2⟩

lemma efq_level (hS : S ⊆ range v) (h : 2^(j/2) ≤ efsQuota S u j) :
    j < 4*v := by
  have hn : (efqAnn S u j).Nonempty := card_pos.mp ((Nat.two_pow_pos _).trans_le h)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hr,y,hy,hl,_⟩ := mem_filter.mp hi
  have hl' := (mem_Ico.mp hr).1
  have hy' := mem_range.mp (hS hy)
  have he : j < 2^j := Nat.lt_two_pow_self
  have he' : i < 2^i := Nat.lt_two_pow_self
  omega

lemma efq_half_big (hk : 16 ≤ K) (hj : K*(H+1)^2 ≤ 2^j) : H < efqHalf j := by
  have hh : 16*(H+1)^2 ≤ 2^j := (Nat.mul_le_mul_right _ hk).trans hj
  have hp : 2^j ≤ 2^(j/2+j/2+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,pow_add] at hp
  unfold efqHalf
  by_contra! h
  have ht : 2^(j/2) ≤ 2*H+1 := by omega
  nlinarith [Nat.mul_le_mul ht ht]

lemma efq_reach (hk : 16 ≤ K) (hj : K*(H+1)^2 ≤ 2^j)
    (hu : u + 2^(2^j) ≤ t + (t-u)) : u + 2^(2^j/2) ≤ t := by
  have hp := Nat.two_pow_pos j
  have hh : 2 ≤ 2^j := by
    have hc : 1 ≤ (H+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have he := Nat.mul_le_mul hk hc
    omega
  have he : 2^(2^j/2+1) ≤ 2^(2^j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at he
  omega

end EPFQuotaOpen

section EPFQuotaSweep
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

lemma efq_sweep (S : Finset ℕ) (f g : ℕ → ℕ) (hg : ∀ i ∈ S, f i < g i) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i < j → g i ≤ f j) ∧
      ∀ j ∈ S, ∃ i ∈ T, i ≤ j ∧ f j < g i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩
    let i := S.min' h
    let U := S.filter fun j => g i ≤ f j
    have hi : i ∈ S := S.min'_mem h
    have hi' : i ∉ U := fun hi' => (hg i hi).not_ge (mem_filter.mp hi').2
    have hs : U ⊆ S := filter_subset _ _
    have hs' : U ⊂ S := ⟨hs,fun h => hi' (h hi)⟩
    obtain ⟨T,ht,hsep,hT⟩ := ih U hs' (fun j hj => hg _ (hs hj))
    refine ⟨insert i T,insert_subset hi (ht.trans hs),?_,?_⟩
    · intro j hj l hl hjl
      have hl' : l ∈ T := by
        rcases mem_insert.mp hl with rfl|he
        · exact False.elim (hjl.not_ge (min'_le _ _ (insert_subset hi (ht.trans hs) hj)))
        · exact he
      rcases mem_insert.mp hj with rfl|he
      · exact (mem_filter.mp (ht hl')).2
      · exact hsep _ he _ hl' hjl
    · intro j hj
      by_cases hh : f j < g i
      · exact ⟨i,mem_insert_self _ _,min'_le _ _ hj,hh⟩
      obtain ⟨l,hl,he,hf⟩ := hT j (mem_filter.mpr ⟨hj,not_lt.mp hh⟩)
      exact ⟨l,mem_insert_of_mem hl,he,hf⟩

lemma efq_sweep_count (I : Finset ℕ) (f g : ℕ → ℕ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → g i ≤ f j)
    (hH : ∀ i ∈ I, H ≤ (S ∩ Ico (f i) (g i)).card) :
    I.card * H ≤ S.card := by
  let V (i) := S ∩ Ico (f i) (g i)
  have hd : (I:Set ℕ).PairwiseDisjoint V := by
    intro i hi j hj h
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp (mem_inter.mp hx).2
    obtain ⟨h₂,h₃⟩ := mem_Ico.mp (mem_inter.mp hx').2
    rcases lt_or_gt_of_ne h with h|h
    · exact h₁.not_ge ((hsep i hi j hj h).trans h₂)
    · exact h₃.not_ge ((hsep j hj i hi h).trans h₀)
  have hs : I.biUnion V ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hi).1
  have hc := card_le_card hs
  rw [card_biUnion hd] at hc
  have he := (sum_le_sum hH).trans hc
  rw [sum_const,nsmul_eq_mul] at he
  exact he

end EPFQuotaSweep

section EPFQuotaGeometric
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

noncomputable def efqFee (j : ℕ) := 3*((j:ℝ)+1)
noncomputable def efqDecay (j : ℕ) := (15/16:ℝ)^j

lemma efq_fee_nn (j : ℕ) : 0 ≤ efqFee j := by unfold efqFee;positivity
lemma efq_decay_nn (j : ℕ) : 0 ≤ efqDecay j := by unfold efqDecay;positivity

lemma efq_fee_bound (j : ℕ) : efqFee j ≤ 12*(5/4:ℝ)^j := by
  induction j with
  | zero => norm_num [efqFee]
  | succ j ih =>
    unfold efqFee at *
    rw [Nat.cast_succ,pow_succ]
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/4) (n:=j)
    linarith

lemma efq_block_bound (j : ℕ) : (4/3:ℝ)^j ≤ 2*2^(j/2) := by
  have hh : (4/3:ℝ)^j ≤ (4/3:ℝ)^(2*(j/2)+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ,pow_mul] at hh
  have he := pow_le_pow_left₀ (by norm_num : 0 ≤ ((4/3:ℝ)^2)) (by norm_num :
    (4/3:ℝ)^2 ≤ 2) (j/2)
  linarith [show 0 ≤ (2:ℝ)^(j/2) by positivity]

lemma efq_fee_half (hj : 2 ≤ j) :
    efqFee j ≤ 48*efqDecay j*(efqHalf j:ℝ) := by
  have hpow : 2*(efqHalf j:ℝ) = (2:ℝ)^(j/2) := by
    have hh : 2 ∣ 2^(j/2) := dvd_pow_self _ (by omega)
    exact_mod_cast Nat.mul_div_cancel' hh
  have hh := mul_le_mul_of_nonneg_left (efq_block_bound j)
    (show 0 ≤ 12*efqDecay j by have := efq_decay_nn j; positivity)
  have he : efqDecay j*(4/3:ℝ)^j = (5/4:ℝ)^j := by
    rw [efqDecay,← mul_pow];norm_num
  rw [mul_assoc,he,← hpow] at hh
  linarith [efq_fee_bound j]

lemma efq_fee_sum (J n : ℕ) :
    ∑ j ∈ Ico J n, 48*efqDecay j ≤ 768*efqDecay J := by
  rcases le_total J n with h|h
  · have hh (j : ℕ) : 48*efqDecay j = 768*efqDecay j - 768*efqDecay (j+1) := by
      unfold efqDecay
      rw [pow_succ]
      ring
    simp_rw [hh]
    rw [sum_Ico_eq_sub _ h,sum_range_sub',sum_range_sub']
    linarith [efq_decay_nn n]
  · rw [Ico_eq_empty_of_le h,sum_empty]
    exact mul_nonneg (by norm_num) (efq_decay_nn _)

lemma efq_threshold (he : 0 < ε) : ∃ J : ℕ, 4 ≤ J ∧ 768*efqDecay J ≤ ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)
  obtain ⟨J,hJ,hE⟩ := ((Filter.eventually_ge_atTop (4:ℕ)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < ε/768 by positivity)))).exists
  exact ⟨J,hJ,by unfold efqDecay;linarith⟩

end EPFQuotaGeometric

section EPFQuotaRoute
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

abbrev efqLabel := ℕ × ℕ × ℕ
noncomputable def efqAmount (r : efqLabel) := efqFee r.2.1

def efqRows (m j : ℕ) : Finset efqLabel :=
  range m ×ˢ ( {j} ×ˢ range (2^j+1) )

structure efqRoute (m J : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (P : Finset efqLabel) : Prop where
  certify : ∀ i j r, (i,j,r) ∈ P → efqDeposit S (f i) j r
  locate : ∀ i < m, ∀ j, J ≤ j → 2^(j/2) ≤ efsQuota S (f i) j →
    ∃ l r, (l,j,r) ∈ P ∧ l ≤ i ∧ f i < f l + 2^r

lemma efq_one_row (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) (hj : 2 ≤ j) :
    ∃ P : Finset efqLabel, P ⊆ efqRows m j ∧
      (∀ i j r, (i,j,r) ∈ P → efqDeposit S (f i) j r) ∧
      (∀ i < m, 2^(j/2) ≤ efsQuota S (f i) j →
        ∃ l r, (l,j,r) ∈ P ∧ l ≤ i ∧ f i < f l + 2^r) ∧
      ∑ x ∈ P, efqAmount x ≤ 48*efqDecay j*S.card := by
  let T := (range m).filter fun i => 2^(j/2) ≤ efsQuota S (f i) j
  have hh (i : ℕ) (hi : i ∈ T) := efq_open (mem_filter.mp hi).2
  choose! r hr using hh
  let g (i) := f i + 2^(r i)
  obtain ⟨I,hI,hs,hh⟩ := efq_sweep T f g (fun i _ =>
    Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  let p (i : ℕ) := (i,j,r i)
  refine ⟨I.image p,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hc := (hr i (hI hi)).1
    exact mem_product.mpr ⟨(mem_filter.mp (hI hi)).1,
      mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr (by unfold p;simp;omega)⟩⟩
  · intro i j' r' hh'
    obtain ⟨l,hl,h⟩ := mem_image.mp hh'
    simp only [p,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact hr l (hI hl)
  · intro i hi h
    obtain ⟨l,hl,hh',hh''⟩ := hh i (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
    exact ⟨l,r l,mem_image_of_mem p hl,hh',hh''⟩
  · have hc := efq_sweep_count I f g hs (fun i hi => (hr i (hI hi)).2.1)
    have hcc : (I.card:ℝ)*efqHalf j ≤ S.card := by exact_mod_cast hc
    rw [sum_image (by intro i hi k hk h;exact (Prod.mk.inj h).1)]
    change ∑ _ ∈ I, efqFee j ≤ _
    rw [sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (efq_fee_half hj) (Nat.cast_nonneg I.card),
      mul_le_mul_of_nonneg_left hcc (by have := efq_decay_nn j; positivity :
        0 ≤ 48*efqDecay j)]

end EPFQuotaRoute

section EPFQuotaList
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

def efqUniverse (m v : ℕ) := (range (4*v)).biUnion (efqRows m)

noncomputable def efqPlan (m v k : ℕ) (ε : ℝ) :=
  (efqUniverse m v).powerset.filter fun P => (∑ z ∈ P, efqAmount z) ≤ ε*k

lemma efq_row_mark {x : efqLabel} (h : x ∈ efqRows m j) : x.2.1 = j :=
  mem_singleton.mp (mem_product.mp (mem_product.mp h).2).1

lemma efq_row_disjoint (I : Finset ℕ) (p : ℕ → Finset efqLabel)
    (h : ∀ i ∈ I, p i ⊆ efqRows m i) : (I:Set ℕ).PairwiseDisjoint p := by
  intro i hi j hj he
  exact disjoint_left.mpr fun x hx hx' =>
    he ((efq_row_mark (h _ hi hx)).symm.trans (efq_row_mark (h _ hj hx')))

lemma efq_plan (hS : S ⊆ range v) (hs : S.card ≤ k)
    (hj : 2 ≤ J) (he : 768*efqDecay J ≤ ε) (f : ℕ → ℕ) (m : ℕ) :
    ∃ P ∈ efqPlan m v k ε, efqRoute m J f S P := by
  let I := Ico J (4*v)
  have hh (j) (hj' : j ∈ I) := efq_one_row S f m (hj.trans (mem_Ico.mp hj').1)
  choose! p hp hc hl hc' using hh
  let P := I.biUnion p
  have hsub : P ⊆ efqUniverse m v := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (mem_Ico.mp hj).2,hp _ hj hx⟩
  have hfee : (∑ z ∈ P, efqAmount z) ≤ ε*k := by
    unfold P
    rw [sum_biUnion (efq_row_disjoint I p hp)]
    exact (sum_le_sum hc').trans (by
      rw [← sum_mul]
      exact mul_le_mul ((efq_fee_sum J _).trans he) (Nat.cast_le.mpr hs) (Nat.cast_nonneg _)
        ((mul_nonneg (by norm_num) (efq_decay_nn J)).trans he))
  refine ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hsub,hfee⟩,⟨?_,?_⟩⟩
  · intro i j r h
    obtain ⟨l,hL,h₀⟩ := mem_biUnion.mp h
    exact hc l hL _ _ _ h₀
  · intro i hi j hj' h
    have hI : j ∈ I := mem_Ico.mpr ⟨hj',efq_level hS h⟩
    obtain ⟨l,r,h₀,h₁,h₂⟩ := hl j hI i hi h
    exact ⟨l,r,mem_biUnion.mpr ⟨j,hI,h₀⟩,h₁,h₂⟩

end EPFQuotaList
