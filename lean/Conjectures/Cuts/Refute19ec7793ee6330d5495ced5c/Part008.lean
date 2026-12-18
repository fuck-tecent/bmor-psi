import Conjectures.Cuts.Refute19ec7793ee6330d5495ced5c.Part007

section
open Finset (card_le_card card_le_card_of_injOn card_pos card_sigma card_union_le filter_subset
  mem_Icc mem_filter mem_image mem_inter mem_powersetCard mem_product mem_sigma
  mem_sub mem_union sum_congr sum_filter sum_le_sum sum_nonneg sum_product)
section
section

namespace GS.OG

open scoped BigOperators Pointwise

open SP

universe u v w

section Em

theorem oF {ι : Type v} {κ : Type w}
    (I : Finset ι) (J : Finset κ) (f : ι -> ℝ) (g : κ -> ℝ) (φ : ι -> κ)
    (hma : ∀ i ∈ I, φ i ∈ J)
    (hinj : Set.InjOn φ (I : Set ι))
    (Ht : ∀ i ∈ I, f i <= g (φ i))
    (hzero : ∀ j ∈ J, 0 <= g j) :
    (∑ i ∈ I, f i) <= ∑ j ∈ J, g j := by
  classical
  calc
    _ <= ∑ i ∈ I, g (φ i) := sum_le_sum Ht
    _ = ∑ j ∈ I.image φ, g j := (Finset.sum_image hinj).symm
    _ <= _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact hma i hi)
      (fun j hj _ => hzero j hj)

end Em

section WG

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def pR (A T : Finset G) (x : G) : Finset G :=
  T.filter (fun t => x - t ∈ A)

theorem MP (A T : Finset G) (x t : G) :
    t ∈ pR A T x ↔ t ∈ T /\ x - t ∈ A := mem_filter

theorem pN (A T : Finset G) (x : G) : pR A T x ⊆ T :=
  filter_subset _ _

def mS (x : G) (U : Finset G) : Finset G := U.image (fun u => x - u)

theorem me (x t : G) (U : Finset G) :
    t ∈ mS x U ↔ x - t ∈ U := by
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    simpa only [sub_sub_cancel] using hu
  · exact fun ht => Finset.mem_image.mpr ⟨x - t, ht, sub_sub_cancel x t⟩

theorem mK (x : G) (U : Finset G) :
    mS x (mS x U) = U := by
  ext t
  simp only [me, sub_sub_cancel]

theorem mj (x : G) : Function.Injective (mS x) := by
  intro U V h
  have h' := congrArg (mS x) h
  simpa only [mK] using h'

theorem cr (x : G) (U : Finset G) :
    (mS x U).card = U.card := by
  exact CM.CI x U

theorem fk (P V S U : Finset G) (x : G)
    (Hv : Disjoint P V) (Hu : U ⊆ V) :
    Disjoint (pR P S x) (mS x U) := by
  apply Finset.disjoint_left.mpr
  intro t Hq Ht
  exact Finset.disjoint_left.mp Hv ((MP P S x t).mp Hq).2
    (Hu ((me x t U).mp Ht))

abbrev SW (G : Type u) := Σ _ : G, Finset G × Finset G

def sW (A T Z : Finset G) (c j : ℕ) : Finset (SW G) :=
  Z.sigma fun x =>
    (((pR A T x).powersetCard c).product (T.powersetCard j)).filter
      (fun qm => Disjoint qm.1 qm.2)

def Sr (w : SW G) : Finset G := w.2.1 ∪ w.2.2

def iS (w : SW G) : Finset G := mS w.1 w.2.2

theorem mW (A T Z : Finset G) (c j : ℕ)
    (w : SW G) :
    w ∈ sW A T Z c j ↔ w.1 ∈ Z /\
      (w.2.1 ⊆ pR A T w.1 /\ w.2.1.card = c) /\
      (w.2.2 ⊆ T /\ w.2.2.card = j) /\ Disjoint w.2.1 w.2.2 := by
  simp [sW, and_assoc]

theorem Su (A T Z : Finset G) (c j : ℕ)
    (w : SW G) (hw : w ∈ sW A T Z c j) :
    Sr w ⊆ T := by
  obtain ⟨_, hQ, hM, _⟩ := (mW A T Z c j w).mp hw
  exact Finset.union_subset (hQ.1.trans (pN A T w.1)) hM.1

theorem CR (A T Z : Finset G) (c j : ℕ)
    (w : SW G) (hw : w ∈ sW A T Z c j) :
    (Sr w).card = c + j := by
  obtain ⟨_, hQ, hM, hdi⟩ := (mW A T Z c j w).mp hw
  simp only [Sr, Finset.card_union_of_disjoint hdi, hQ.2, hM.2]

theorem cI (A T Z : Finset G) (c j : ℕ)
    (w : SW G) (hw : w ∈ sW A T Z c j) :
    (iS w).card = j := by
  rw [iS, cr]
  exact ((mW A T Z c j w).mp hw).2.2.1.2

theorem cb {α : Type*} {β : α -> Type*} (s : Finset α)
    (f : (i : α) -> Finset (β i)) {b : ℕ} (h : ∀ i ∈ s, (f i).card <= b) :
    (s.sigma f).card <= s.card * b := by
  rw [card_sigma]
  exact s.sum_le_card_nsmul _ b h

theorem CB {α β : Type*} [DecidableEq α]
    (T : Finset α) (j : ℕ) (f : Finset α -> Finset β) {b : ℕ}
    (h : ∀ M, M ⊆ T -> M.card = j -> (f M).card <= b) :
    ((T.powersetCard j).sigma f).card <= T.card^j * b := by
  refine (cb _ _ (fun M hM => h M (mem_powersetCard.mp hM).1
    (mem_powersetCard.mp hM).2)).trans (Nat.mul_le_mul_right _ ?_)
  simpa using Nat.choose_le_pow T.card j

abbrev WL (I : Finset (G × Finset G)) (P V S Z : Finset G) (c j : ℕ) :=
  ∀ i ∈ I, i.1 ∈ Z /\ rC P S i.1 = c /\
    i.2 ⊆ V /\ mS i.1 i.2 ⊆ S /\ i.2.card = j

abbrev Rc (A T Z : Finset G) (R : ℕ) :=
  ∀ x ∈ Z, rC A T x <= R

theorem WI (A T Z : Finset G) (c j R : ℕ)
    (hR : Rc A T Z R) :
    (sW A T Z c j).card <= Z.card * (R ^ c * T.card ^ j) := by
  apply cb
  intro x hx
  refine (Finset.card_filter_le ..).trans ?_
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  exact Nat.mul_le_mul
    ((Nat.choose_le_choose c (hR x hx)).trans (Nat.choose_le_pow R c)) (Nat.choose_le_pow T.card j)

def aW (P S : Finset G) (i : G × Finset G) : SW G :=
  ⟨i.1, pR P S i.1, mS i.1 i.2⟩

theorem ai (P S : Finset G) :
    Function.Injective (aW P S) := by
  rintro ⟨x, U⟩ ⟨y, V⟩ h
  have Hx : x = y := congrArg Sigma.fst h
  subst y
  have hM : mS x U = mS x V := by
    exact congrArg (fun w : SW G => w.2.2) h
  exact Prod.ext rfl (mj x hM)

theorem iW (P S : Finset G) (i : G × Finset G) :
    iS (aW P S i) = i.2 := by
  exact mK i.1 i.2

theorem AM {A T Z P V S : Finset G} {c j : ℕ}
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (i : G × Finset G) (hx : i.1 ∈ Z)
    (hc : rC P S i.1 = c) (Hu : i.2 ⊆ V)
    (hMS : mS i.1 i.2 ⊆ S) (hj : i.2.card = j) :
    aW P S i ∈ sW A T Z c j := by
  apply (mW A T Z c j _).mpr
  refine ⟨hx, ⟨?_, hc⟩, ⟨hMS.trans Ht, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨htS, HT⟩ := (MP P S i.1 t).mp ht
    exact (MP A T i.1 t).mpr ⟨Ht htS, hPA HT⟩
  · change (mS i.1 i.2).card = j
    simpa only [cr] using hj
  · exact fk P V S i.2 i.1 Hv Hu

theorem Ac (P S : Finset G) (i : G × Finset G)
    (hMS : mS i.1 i.2 ⊆ S) :
    Sr (aW P S i) ⊆ S :=
  Finset.union_subset (pN P S i.1) hMS

end WG

section Mj

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

noncomputable def mM (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) (S : Finset G) : ℝ :=
  cS (sW A T Z c j) Sr
    (fun _ => K / θ ^ (c + j) * ρ ^ j) S

theorem mz (A T Z : Finset G) (c j : ℕ)
    {θ K ρ : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (S : Finset G) :
    0 <= mM A T Z c j θ K ρ S := by
  unfold mM cS
  apply sum_nonneg
  intro w _
  split_ifs
  · exact mul_nonneg (div_nonneg hK (pow_nonneg Ht _)) (pow_nonneg Hr _)
  · exact le_rfl

theorem BA (A T Z : Finset G) (c j : ℕ)
    {θ : ℝ} (Ht : θ ≠ 0) (K ρ : ℝ) :
    bm T θ (mM A T Z c j θ K ρ) =
      (sW A T Z c j).card * (K * ρ ^ j) := by
  change bm T θ (cS (sW A T Z c j)
    Sr (fun _ => K / θ ^ (c + j) * ρ ^ j)) = _
  rw [WC.bS T θ _ _ _
    (Su A T Z c j)]
  calc
    _ = ∑ _w ∈ sW A T Z c j, K * ρ ^ j := by
      apply sum_congr rfl
      intro w hw
      rw [CR A T Z c j w hw]
      field_simp
    _ = _ := by simp

theorem bj (A T Z : Finset G) (c j R : ℕ)
    (hR : Rc A T Z R)
    {θ K ρ : ℝ} (Ht : θ ≠ 0) (hK : 0 <= K) (Hr : 0 <= ρ) :
    bm T θ (mM A T Z c j θ K ρ) <=
      (Z.card : ℝ) * (R : ℝ) ^ c * K * ((T.card : ℝ) * ρ) ^ j := by
  rw [BA A T Z c j Ht K ρ]
  calc
    _ <= (Z.card * (R ^ c * T.card ^ j) : ℕ) * (K * ρ ^ j) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast WI A T Z c j R hR)
        (mul_nonneg hK (pow_nonneg Hr _))
    _ = _ := by push_cast; rw [mul_pow]; ring

theorem Ae (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, weight i <= K / θ ^ (c + j)) :
    (∑ i ∈ I, weight i * ρ ^ i.2.card) <= mM A T Z c j θ K ρ S := by
  classical
  unfold mM cS
  apply oF I (sW A T Z c j) _ _ (aW P S)
  · intro i hi
    obtain ⟨hx, hc, hV, hM, hj⟩ := HB i hi
    exact AM hPA Ht Hv i hx hc hV hM hj
  · exact (ai P S).injOn
  · intro i hi
    obtain ⟨_, _, _, hM, hj⟩ := HB i hi
    rw [if_pos (Ac P S i hM), hj]
    exact mul_le_mul_of_nonneg_right (Hw i hi) (pow_nonneg Hr _)
  · intro w _
    split_ifs
    · exact mul_nonneg (div_nonneg hK (pow_nonneg hθ _)) (pow_nonneg Hr _)
    · exact le_rfl

theorem aB (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, weight i <= K / θ ^ (c + j)) :
    bm V ρ (cS I Prod.snd weight) <=
      mM A T Z c j θ K ρ S := by
  rw [WC.bS V ρ I Prod.snd weight
    (fun i hi => (HB i hi).2.2.1)]
  exact Ae A T Z P V S c j hPA Ht Hv I weight
    hθ hK Hr HB Hw

end Mj

section OM

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

noncomputable def oW (Aa ρ : ℝ) (w v : SW G) : ℝ :=
  if Disjoint (iS w) (iS v) then 0 else
    Aa ^ 2 * ρ ^ (iS w ∪ iS v).card

theorem ON (Aa : ℝ) {ρ : ℝ} (Hr : 0 <= ρ)
    (w v : SW G) : 0 <= oW Aa ρ w v := by
  unfold oW
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg Hr _)

noncomputable def oM (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) (S : Finset G) : ℝ :=
  cS ((sW A T Z c j).product (sW A T Z c j))
    (fun wv => Sr wv.1 ∪ Sr wv.2)
    (fun wv => oW (K / θ ^ (c + j)) ρ wv.1 wv.2) S

theorem Oa (A T Z : Finset G) (c j : ℕ)
    (θ K : ℝ) {ρ : ℝ} (Hr : 0 <= ρ) (S : Finset G) :
    0 <= oM A T Z c j θ K ρ S := by
  unfold oM cS
  apply sum_nonneg
  intro wv _
  split_ifs
  · exact ON _ Hr _ _
  · exact le_rfl

theorem Bo (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) =
      ∑ w ∈ sW A T Z c j, ∑ v ∈ sW A T Z c j,
        oW (K / θ ^ (c + j)) ρ w v *
          θ ^ (Sr w ∪ Sr v).card := by
  change bm T θ (cS _ _ _) = _
  rw [WC.bS]
  · exact sum_product _ _ _
  · intro wv Hw
    obtain ⟨hw, hv⟩ := mem_product.mp Hw
    exact Finset.union_subset (Su A T Z c j _ hw)
      (Su A T Z c j _ hv)

theorem aw (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, 0 <= weight i /\ weight i <= K / θ ^ (c + j)) :
    WC.wO I Prod.snd weight ρ <=
      oM A T Z c j θ K ρ S := by
  classical
  have hhA : 0 <= K / θ ^ (c + j) := div_nonneg hK (pow_nonneg hθ _)
  have hlift (i : G × Finset G) (hi : i ∈ I) :
      aW P S i ∈ sW A T Z c j := by
    obtain ⟨hx, hc, hV, hM, hj⟩ := HB i hi
    exact AM hPA hST Hv i hx hc hV hM hj
  have Ht (i : G × Finset G) (hi : i ∈ I) :
      Sr (aW P S i) ⊆ S :=
    Ac P S i (HB i hi).2.2.2.1
  rw [WC.wS]
  change (∑ i ∈ I, ∑ i' ∈ I, if Disjoint i.2 i'.2 then 0 else
    weight i * weight i' * ρ ^ (i.2 ∪ i'.2).card) <= _
  rw [← sum_product I I (fun ii => if Disjoint ii.1.2 ii.2.2 then 0 else
    weight ii.1 * weight ii.2 * ρ ^ (ii.1.2 ∪ ii.2.2).card)]
  unfold oM cS
  apply oF (I.product I)
    ((sW A T Z c j).product (sW A T Z c j)) _ _
    (fun ii => (aW P S ii.1, aW P S ii.2))
  · intro ii hii
    obtain ⟨hi, hi'⟩ := mem_product.mp hii
    exact mem_product.mpr ⟨hlift ii.1 hi, hlift ii.2 hi'⟩
  · intro ii _ jj _ h
    exact Prod.ext
      (ai P S (congrArg Prod.fst h))
      (ai P S (congrArg Prod.snd h))
  · intro ii hii
    obtain ⟨hi, hi'⟩ := mem_product.mp hii
    rw [if_pos (Finset.union_subset (Ht ii.1 hi) (Ht ii.2 hi'))]
    simp only [oW, iW]
    by_cases hdi : Disjoint ii.1.2 ii.2.2
    · simp only [hdi, ite_true, le_refl]
    · simp only [hdi, ite_false]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg Hr _)
      simpa only [pow_two] using mul_le_mul (Hw ii.1 hi).2
        (Hw ii.2 hi').2 (Hw ii.2 hi').1 hhA
  · intro wv _
    split_ifs
    · exact ON _ Hr _ _
    · exact le_rfl

end OM

section Sg

variable {α : Type u} [DecidableEq α]

def iF (T F : Finset α) (j u : ℕ) : Finset (Finset α) :=
  (T.powersetCard j).filter (fun N => (N ∩ F).card = u)

theorem mi (T F N : Finset α) (j u : ℕ) :
    N ∈ iF T F j u ↔ N ⊆ T /\ N.card = j /\ (N ∩ F).card = u := by
  simp [iF, and_assoc]

theorem Cu (T F N : Finset α) (j u : ℕ)
    (hN : N ∈ iF T F j u) : (N \ F).card = j - u := by
  obtain ⟨_, hj, hu⟩ := (mi T F N j u).mp hN
  have hc := Finset.card_sdiff_add_card_inter N F
  omega

theorem Sj (F : Finset α) :
    Function.Injective (fun N : Finset α => (N ∩ F, N \ F)) := by
  intro N M h
  have h' := congrArg (fun q : Finset α × Finset α => q.2 ∪ q.1) h
  simpa only [Finset.sdiff_union_inter] using h'

theorem card_intersectionFamily_le (T F : Finset α) (j u : ℕ) :
    (iF T F j u).card <= 2 ^ F.card * T.card ^ (j - u) := by
  calc
    _ <= (F.powerset.product (T.powersetCard (j - u))).card := by
      apply card_le_card_of_injOn (fun N => (N ∩ F, N \ F))
      · intro N hN
        obtain ⟨Hn, _, _⟩ := (mi T F N j u).mp hN
        exact mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans Hn,
            Cu T F N j u hN⟩⟩
      · exact (Sj F).injOn
    _ = 2 ^ F.card * T.card.choose (j - u) := by simp
    _ <= _ := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

def mF (T E : Finset α) (n : ℕ) : Finset (Finset α) :=
  (T.powersetCard n).filter (fun N => (N ∩ E).Nonempty)

theorem Mz (T E : Finset α) : mF T E 0 = ∅ := by
  simp [mF]

theorem Cy (T E : Finset α) (n : ℕ) (hn : 0 < n) (Ht : E ⊆ T) :
    (mF T E n).card <= E.card * T.card ^ (n - 1) := by
  have Hv : mF T E n ⊆
      E.biUnion (fun t => (T.powersetCard n).filter (fun N => t ∈ N)) := by
    intro N hN
    obtain ⟨Hn, t, ht⟩ := mem_filter.mp hN
    obtain ⟨htN, HT⟩ := mem_inter.mp ht
    exact Finset.mem_biUnion.mpr ⟨t, HT, mem_filter.mpr ⟨Hn, htN⟩⟩
  calc
    _ <= (E.biUnion (fun t => (T.powersetCard n).filter (fun N => t ∈ N))).card :=
      card_le_card Hv
    _ <= ∑ t ∈ E, ((T.powersetCard n).filter (fun N => t ∈ N)).card :=
      Finset.card_biUnion_le
    _ <= ∑ _t ∈ E, T.card ^ (n - 1) := by
      apply sum_le_sum
      intro t ht
      have hc := Finset.card_filter_powersetCard_subset {t} T n
        (Finset.singleton_subset_iff.mpr (Ht ht)) (by simpa using Nat.succ_le_of_lt hn)
      have hc' : ((T.powersetCard n).filter (fun N => t ∈ N)).card =
          (T.card - 1).choose (n - 1) := by simpa using hc
      rw [hc']
      exact (Nat.choose_le_choose (n - 1) (Nat.sub_le _ _)).trans
        (Nat.choose_le_pow _ _)
    _ = _ := by simp

theorem CY (T E : Finset α) (n : ℕ) (Ht : E ⊆ T) :
    T.card * (mF T E n).card <= E.card * T.card ^ n := by
  cases n with
  | zero => simp [Mz]
  | succ n =>
    calc
      _ <= T.card * (E.card * T.card ^ n) := Nat.mul_le_mul_left _
        (by simpa using Cy T E (n + 1) (Nat.succ_pos n) Ht)
      _ = _ := by rw [pow_succ]; ring

def rD (T F E : Finset α) (j u : ℕ) : Finset (Finset α) :=
  (iF T F j u).filter (fun N => ((N \ F) ∩ E).Nonempty)

theorem card_residualMeetingFamily_le (T F E : Finset α) (j u : ℕ) :
    (rD T F E j u).card <=
      2 ^ F.card * (mF T E (j - u)).card := by
  calc
    _ <= (F.powerset.product (mF T E (j - u))).card := by
      apply card_le_card_of_injOn (fun N => (N ∩ F, N \ F))
      · intro N hN
        obtain ⟨hN, Ht⟩ := mem_filter.mp hN
        obtain ⟨Hn, _, _⟩ := (mi T F N j u).mp hN
        exact mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨Finset.sdiff_subset.trans Hn, Cu T F N j u hN⟩, Ht⟩⟩
      · exact (Sj F).injOn
    _ = _ := by simp

end Sg

section MI

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def sB (d : G) (M : Finset G) : Finset G := M.image (fun t => t - d)

theorem Cr (d : G) (M : Finset G) :
    (sB d M).card = M.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact sub_left_injective h

theorem sh (d t : G) (M : Finset G) :
    t ∈ sB d M ↔ t + d ∈ M := by
  constructor
  · intro ht
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ht
    simpa using hm
  · intro ht
    exact mem_image.mpr ⟨t + d, ht, by abel⟩

def Mr (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Σ _d : G, Finset G) :=
  (T.powersetCard j).sigma fun M =>
    (M - T).sigma fun d => iF T (sB d M) j u

theorem Ma (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    (Mr T j u).card <=
      j * 2 ^ j * T.card ^ (2 * j - u + 1) := by
  unfold Mr
  refine (CB T j _ (b := j*T.card*(2^j*T.card^(j-u))) ?_).trans_eq ?_
  · intro M _ hM
    refine (cb _ _ (b := 2^j*T.card^(j-u)) (fun d _ => by
      simpa only [Cr, hM] using card_intersectionFamily_le T (sB d M) j u)).trans ?_
    apply Nat.mul_le_mul_right
    simpa only [hM] using (Finset.card_sub_le (s:=M) (t:=T))
  · rw [show 2*j-u+1 = j+(j-u)+1 by omega, pow_succ, pow_add]
    ring

def Lm (T M : Finset G) (j u : ℕ) :
    Finset (Σ _d : G, Finset G) :=
  (M - T).sigma fun d =>
    (iF T (sB d M) j u).filter (fun N => (M ∩ N).Nonempty)

theorem Lc (T M : Finset G) (j u : ℕ) :
    Lm T M j u ⊆
      ((M - M).sigma fun d => iF T (sB d M) j u) ∪
      ((M - T).sigma fun d => rD T (sB d M) M j u) := by
  intro dn Hn
  obtain ⟨hd, hN⟩ := mem_sigma.mp Hn
  obtain ⟨hN, hco⟩ := mem_filter.mp hN
  by_cases hMM : dn.1 ∈ M - M
  · exact Finset.mem_union_left _ (mem_sigma.mpr ⟨hMM, hN⟩)
  · apply Finset.mem_union_right
    apply mem_sigma.mpr
    refine ⟨hd, mem_filter.mpr ⟨hN, ?_⟩⟩
    obtain ⟨t, ht⟩ := hco
    obtain ⟨Ht, htN⟩ := mem_inter.mp ht
    have HT : t ∉ sB dn.1 M := by
      intro ht
      apply hMM
      exact mem_sub.mpr ⟨t + dn.1, (sh dn.1 t M).mp ht,
        t, Ht, by abel⟩
    exact ⟨t, mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨htN, HT⟩, Ht⟩⟩

theorem cK (T M : Finset G) (j u : ℕ)
    (Ht : M ⊆ T) (Hj : M.card = j) :
    (Lm T M j u).card <=
      2 * j ^ 2 * 2 ^ j * T.card ^ (j - u) := by
  let t := T.card^(j-u)
  let r := (mF T M (j-u)).card
  have hm (U : Finset G) : (M-U).card <= j*U.card := by
    simpa only [Hj] using (Finset.card_sub_le (s:=M) (t:=U))
  have first := cb (M-M) (fun d => iF T (sB d M) j u)
    (b:=2^j*t) (fun d _ => by simpa only [t,Cr,Hj] using
      card_intersectionFamily_le T (sB d M) j u)
  have second := cb (M-T) (fun d => rD T (sB d M) M j u)
    (b:=2^j*r) (fun d _ => by simpa only [r,Cr,Hj] using
      card_residualMeetingFamily_le T (sB d M) M j u)
  have Hn : T.card*r <= j*t := by
    simpa only [r,t,Hj] using CY T M (j-u) Ht
  refine ((card_le_card (Lc T M j u)).trans
    (card_union_le _ _)).trans ?_
  calc
    _ <= (j*j)*(2^j*t) + (j*T.card)*(2^j*r) := Nat.add_le_add
      (first.trans (Nat.mul_le_mul_right _ (by simpa only [Hj] using hm M)))
      (second.trans (Nat.mul_le_mul_right _ (hm T)))
    _ = (j*j)*(2^j*t) + (j*2^j)*(T.card*r) := by ring
    _ <= _ + (j*2^j)*(j*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ Hn) _
    _ = _ := by dsimp [t]; ring

def cL (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Σ _d : G, Finset G) :=
  (T.powersetCard j).sigma fun M => Lm T M j u

theorem ck (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    (cL T j u).card <=
      2 * j ^ 2 * 2 ^ j * T.card ^ (2 * j - u) := by
  unfold cL
  refine (CB T j _ (fun M => cK T M j u)).trans_eq ?_
  rw [show 2*j-u = j+(j-u) by omega, pow_add]
  ring

def sa (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Finset G) :=
  (T.powersetCard j).sigma fun M => iF T M j u

theorem Ck {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    (sa T j u).card <=
      2 ^ j * T.card ^ (2 * j - u) := by
  unfold sa
  refine (CB T j _ (b:=2^j*T.card^(j-u)) ?_).trans_eq ?_
  · intro M _ hM
    simpa only [hM] using card_intersectionFamily_le T M j u
  · rw [show 2*j-u = j+(j-u) by omega, pow_add]
    ring

theorem mSi (x y : G) (M N : Finset G) :
    mS y (mS x M ∩ mS y N) = N ∩ sB (x - y) M := by
  ext t
  have Hx : x - (y - t) = t + (x - y) := by abel
  have Hy : y - (y - t) = t := by abel
  simp only [me, mem_inter, Hx, Hy, sh, and_comm]

theorem ph (x y : G) (M N : Finset G) :
    (mS x M ∩ mS y N).card = (N ∩ sB (x - y) M).card := by
  rw [← cr y (mS x M ∩ mS y N), mSi]

theorem Di (T M N : Finset G) (d : G)
    (Hn : N ⊆ T) (HN : (N ∩ sB d M).Nonempty) : d ∈ M - T := by
  obtain ⟨t, ht⟩ := HN
  obtain ⟨HT, Ht⟩ := mem_inter.mp ht
  exact mem_sub.mpr ⟨t + d, (sh d t M).mp Ht,
    t, Hn HT, by abel⟩

end MI

section fG

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def Pt (Z : Finset G) (d : G) : Finset G :=
  Z.filter (fun x => x - d ∈ Z)

def fc (A T : Finset G) (c : ℕ) (d x : G) : Finset (Finset G × Finset G) :=
  ((pR A T x).powersetCard c).product ((pR A T (x - d)).powersetCard c)

def fP (A T Z : Finset G) (c : ℕ) (d : G) : Finset (SW G) :=
  (Pt Z d).sigma (fc A T c d)

theorem cfR (A T : Finset G) (c R : ℕ) (d x : G)
    (hx : rC A T x <= R) (hy : rC A T (x - d) <= R) :
    (fc A T c d x).card <= R ^ (2 * c) := by
  calc
    (fc A T c d x).card = (rC A T x).choose c *
        (rC A T (x - d)).choose c := by simp [fc, pR, rC]
    _ <= R ^ c * R ^ c := Nat.mul_le_mul
      ((Nat.choose_le_choose c hx).trans (Nat.choose_le_pow R c))
      ((Nat.choose_le_choose c hy).trans (Nat.choose_le_pow R c))
    _ = R ^ (2 * c) := by rw [← pow_add, two_mul]

theorem CL (A T Z : Finset G) (c R : ℕ) (d : G)
    (hR : Rc A T Z R)
    (I : Finset (SW G)) (hI : I ⊆ fP A T Z c d)
    (X : Finset G) (hX : X ⊆ Pt Z d) (IX : ∀ w ∈ I, w.1 ∈ X) :
    I.card <= X.card * R ^ (2 * c) := by
  refine (card_le_card (t:=X.sigma (fc A T c d)) (fun w hw =>
    mem_sigma.mpr ⟨IX w hw, (mem_sigma.mp (hI hw)).2⟩)).trans ?_
  apply cb
  intro x hx
  obtain ⟨Hx, Hy⟩ := mem_filter.mp (hX hx)
  exact cfR A T c R d x (hR _ Hx) (hR _ Hy)

theorem fO (A T Z : Finset G) (c R : ℕ) (d : G)
    (hR : Rc A T Z R) :
    (fP A T Z c d).card <= Z.card * R ^ (2 * c) := by
  calc
    _ <= (Pt Z d).card * R ^ (2 * c) :=
      CL A T Z c R d hR _ (Finset.Subset.refl _)
        _ (Finset.Subset.refl _) (fun w hw => (mem_sigma.mp hw).1)
    _ <= _ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

theorem sCP (A T Z : Finset G) (d : G) :
    (∑ x ∈ Z, (pR A T x ∩ pR A T (x - d)).card) <=
      T.card * (A.filter (fun a => a - d ∈ A)).card := by
  calc
    _ = (Z.sigma fun x => pR A T x ∩ pR A T (x - d)).card :=
      (card_sigma _ _).symm
    _ <= (T.product (A.filter (fun a => a - d ∈ A))).card := by
      apply card_le_card_of_injOn (fun xt => (xt.2, xt.1 - xt.2))
      · intro xt HX
        obtain ⟨_, ht⟩ := mem_sigma.mp HX
        obtain ⟨HT, Hy⟩ := mem_inter.mp ht
        obtain ⟨Ht, Hx⟩ := (MP A T xt.1 xt.2).mp HT
        have hyA := ((MP A T (xt.1 - d) xt.2).mp Hy).2
        have heq : xt.1 - xt.2 - d = (xt.1 - d) - xt.2 := by abel
        exact mem_product.mpr ⟨Ht, mem_filter.mpr ⟨Hx, heq ▸ hyA⟩⟩
      · rintro ⟨x, t⟩ _ ⟨y, s⟩ _ h
        have hts : t = s := congrArg Prod.fst h
        have HY : x - t = y - s := congrArg Prod.snd h
        subst s
        have hXY : x = y := sub_left_injective HY
        subst y
        rfl
    _ = _ := Finset.card_product _ _

theorem Scp (A T Z : Finset G) (J : ℕ)
    (hco : CM.NB A J)
    (d : G) (hd : d ≠ 0) :
    (∑ x ∈ Z, (pR A T x ∩ pR A T (x - d)).card) <= T.card * J := by
  apply (sCP A T Z d).trans
  apply Nat.mul_le_mul_left
  simpa only [sub_eq_add_neg] using hco (-d) (neg_ne_zero.mpr hd)

def fD (A T Z : Finset G) (c : ℕ) (d : G) : Finset (SW G) :=
  (fP A T Z c d).filter (fun w => (w.2.1 ∩ w.2.2).Nonempty)

theorem cfC (A T Z : Finset G) (c R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    (d : G) (hd : d ≠ 0) :
    (fD A T Z c d).card <= T.card * J * R ^ (2 * c) := by
  let X := (Pt Z d).filter fun x => (pR A T x ∩ pR A T (x-d)).Nonempty
  have count : X.card <= T.card * J := by
    refine le_trans ?_ (Scp A T (Pt Z d) J hco d hd)
    rw [show X.card = ∑ x ∈ Pt Z d,
      if (pR A T x ∩ pR A T (x-d)).Nonempty then 1 else 0 by
        simp [X]]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · exact card_pos.mpr h
    · exact Nat.zero_le _
  refine (CL A T Z c R d hR _ (filter_subset ..)
    X (filter_subset ..) ?_).trans (Nat.mul_le_mul_right _ count)
  intro w hw
  obtain ⟨hw,t,ht⟩ := mem_filter.mp hw
  obtain ⟨hx,Hr⟩ := mem_sigma.mp hw
  obtain ⟨h₁,h₂⟩ := mem_product.mp Hr
  obtain ⟨Ht,HT⟩ := mem_inter.mp ht
  exact mem_filter.mpr ⟨hx,t,mem_inter.mpr
    ⟨(mem_powersetCard.mp h₁).1 Ht,(mem_powersetCard.mp h₂).1 HT⟩⟩

theorem cts (A T X M : Finset G) (d : G) :
    (X.filter (fun x => (pR A T (x - d) ∩ M).Nonempty)).card <= A.card * M.card := by
  calc
    _ <= (A + M).card := by
      apply card_le_card_of_injOn (fun x => x - d)
      · intro x hx
        obtain ⟨_, t, ht⟩ := mem_filter.mp hx
        obtain ⟨Hr, HT⟩ := mem_inter.mp ht
        have Ht := ((MP A T (x - d) t).mp Hr).2
        exact Finset.mem_add.mpr ⟨(x - d) - t, Ht, t, HT, by abel⟩
      · intro x _ y _ h
        exact sub_left_injective h
    _ <= _ := Finset.card_add_le

def Cf (A T Z M N : Finset G) (c : ℕ) (d : G) :
    Finset (SW G) :=
  (fP A T Z c d).filter
    (fun w => (w.2.1 ∩ N).Nonempty \/ (w.2.2 ∩ M).Nonempty)

theorem FO (A T Z M N : Finset G) (c R : ℕ)
    (hR : Rc A T Z R) (d : G) :
    (Cf A T Z M N c d).card <=
      (M.card + N.card) * A.card * R ^ (2 * c) := by
  let I := fP A T Z c d
  have count (Q : SW G -> Finset G) (U : Finset G) (e : G)
      (hs : ∀ w ∈ I, Q w ⊆ pR A T (w.1-e)) :
      (I.filter fun w => (Q w ∩ U).Nonempty).card <= A.card*U.card*R^(2*c) := by
    let X := (Pt Z d).filter fun x => (pR A T (x-e) ∩ U).Nonempty
    refine (CL A T Z c R d hR _ (filter_subset ..)
      X (filter_subset ..) ?_).trans (Nat.mul_le_mul_right _
        (cts A T (Pt Z d) U e))
    intro w hw
    obtain ⟨hi,t,ht⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_sigma.mp hi).1,t,mem_inter.mpr
      ⟨hs w hi (mem_inter.mp ht).1,(mem_inter.mp ht).2⟩⟩
  unfold Cf
  rw [Finset.filter_or]
  refine ((card_union_le _ _).trans (Nat.add_le_add
    (count (fun w => w.2.1) N 0 ?_) (count (fun w => w.2.2) M d ?_))).trans_eq (by ring)
  · intro w hw
    simpa only [sub_zero] using (mem_powersetCard.mp
      (mem_product.mp (mem_sigma.mp hw).2).1).1
  · intro w hw
    exact (mem_powersetCard.mp (mem_product.mp (mem_sigma.mp hw).2).2).1

end fG

section Pu

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

abbrev Mc (G : Type u) := Σ _M : Finset G, Σ _d : G, Finset G

def pE (wv : SW G × SW G) :
    Σ _mc : Mc G, SW G :=
  ⟨⟨wv.1.2.2, wv.1.1 - wv.2.1, wv.2.2.2⟩, ⟨wv.1.1, wv.1.2.1, wv.2.2.1⟩⟩

def pd (e : Σ _mc : Mc G, SW G) :
    SW G × SW G :=
  (⟨e.2.1, e.2.2.1, e.1.1⟩, ⟨e.2.1 - e.1.2.1, e.2.2.2, e.1.2.2⟩)

theorem pDe {G : Type*} [AddCommGroup G] [DecidableEq G] (wv : SW G × SW G) :
    pd (pE wv) = wv := by
  rcases wv with ⟨⟨x, Q, M⟩, ⟨y, Q', N⟩⟩
  have Hx : x - (x - y) = y := by abel
  simp only [pd, pE, Hx]

theorem Pe {G : Type*} [AddCommGroup G] [DecidableEq G] : Function.Injective (pE (G := G)) :=
  (show Function.LeftInverse pd pE from pDe).injective

def oP (A T Z : Finset G) (c j u : ℕ) :
    Finset (SW G × SW G) :=
  ((sW A T Z c j).product (sW A T Z c j)).filter
    (fun wv => (iS wv.1 ∩ iS wv.2).card = u)

theorem pa (A T Z : Finset G) (c j u : ℕ) (hu : 0 < u)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u) :
    pE wv ∈ (Mr T j u).sigma
      (fun mc => fP A T Z c mc.2.1) := by
  rcases wv with ⟨⟨x, Q, M⟩, ⟨y, Q', N⟩⟩
  obtain ⟨Hw, HN⟩ := mem_filter.mp Hw
  obtain ⟨hw, hv⟩ := mem_product.mp Hw
  obtain ⟨hx, hQ, hM, _⟩ := (mW A T Z c j _).mp hw
  obtain ⟨hy, Hq, hN, _⟩ := (mW A T Z c j _).mp hv
  have Hn : (N ∩ sB (x - y) M).card = u := by
    rw [← ph x y M N]
    exact HN
  have hd : x - y ∈ M - T := Di T M N (x - y) hN.1
    (card_pos.mp (Hn ▸ hu))
  have Hx : x - (x - y) = y := by abel
  apply mem_sigma.mpr
  constructor
  · exact mem_sigma.mpr ⟨mem_powersetCard.mpr hM,
      mem_sigma.mpr ⟨hd, (mi T (sB (x - y) M) N j u).mpr
        ⟨hN.1, hN.2, Hn⟩⟩⟩
  · change (⟨x, Q, Q'⟩ : SW G) ∈ fP A T Z c (x - y)
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨hx, ?_⟩, mem_product.mpr
      ⟨mem_powersetCard.mpr hQ, ?_⟩⟩
    · simpa only [Hx] using hy
    · apply mem_powersetCard.mpr
      simpa only [Hx] using Hq

theorem cpF {G : Type*} [AddCommGroup G] [DecidableEq G] (I : Finset (SW G × SW G))
    (MC : Finset (Mc G)) (F : Mc G -> Finset (SW G))
    (B : ℕ) (hma : ∀ wv ∈ I, pE wv ∈ MC.sigma F)
    (hF : ∀ mc ∈ MC, (F mc).card <= B) : I.card <= MC.card * B := by
  exact (card_le_card_of_injOn pE hma Pe.injOn).trans
    (cb MC F hF)

theorem CV (A T Z : Finset G) (c j u R : ℕ) (hu : 0 < u) (Hj : u <= j)
    (hR : Rc A T Z R) :
    (oP A T Z c j u).card <=
      (j * 2 ^ j * T.card ^ (2 * j - u + 1)) * (Z.card * R ^ (2 * c)) := by
  apply (cpF (oP A T Z c j u) (Mr T j u)
    (fun mc => fP A T Z c mc.2.1) (Z.card * R ^ (2 * c))
    (pa A T Z c j u hu)
    (fun mc _ => fO A T Z c R mc.2.1 hR)).trans
  exact Nat.mul_le_mul_right _ (Ma T j u Hj)

theorem mg (T : Finset G) (j u : ℕ)
    (mc : Mc G) :
    mc ∈ cL T j u ↔
      mc ∈ Mr T j u /\ (mc.1 ∩ mc.2.2).Nonempty := by
  simp only [cL, Lm, Mr,
    mem_sigma, mem_filter, and_assoc]

theorem SZ (M : Finset G) : sB 0 M = M := by
  simp [sB]

theorem zE (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    ((Mr T j u).filter (fun mc => mc.2.1 = 0)).card <=
      2 ^ j * T.card ^ (2 * j - u) := by
  apply le_trans ?_ (Ck T j u Hj)
  apply card_le_card_of_injOn
    (fun mc : Mc G => (⟨mc.1, mc.2.2⟩ : Σ _M : Finset G, Finset G))
  · intro mc hmc
    obtain ⟨hmc, hd⟩ := mem_filter.mp hmc
    obtain ⟨hM, Hn⟩ := mem_sigma.mp hmc
    obtain ⟨_, hN⟩ := mem_sigma.mp Hn
    apply mem_sigma.mpr
    exact ⟨hM, by simpa only [hd, SZ] using hN⟩
  · rintro ⟨M, d, N⟩ hmc ⟨M', d', N'⟩ hMC h
    have hd : d = 0 := (mem_filter.mp hmc).2
    have hd' : d' = 0 := (mem_filter.mp hMC).2
    have hM : M = M' := congrArg Sigma.fst h
    have hN : N = N' := congrArg (fun q : Σ _M : Finset G, Finset G => q.2) h
    subst d
    subst d'
    subst M'
    subst N'
    rfl

end Pu

section EO

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def oR (z m c j u R : ℕ) : ℕ :=
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * (z * R ^ (2 * c))

def Cp (a z m c j u R J : ℕ) : ℕ :=
  (2 ^ j * m ^ (2 * j - u)) * (z * R ^ (2 * c)) +
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * (m * J * R ^ (2 * c)) +
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * ((2 * j) * a * R ^ (2 * c)) +
  (2 * j ^ 2 * 2 ^ j * m ^ (2 * j - u)) * (z * R ^ (2 * c))

def Ov (A T Z : Finset G) (c j u : ℕ) :
    Finset (SW G × SW G) :=
  (oP A T Z c j u).filter
    (fun wv => ¬ Disjoint (Sr wv.1) (Sr wv.2))

theorem cSC (A T Z : Finset G) (c j u R J : ℕ)
    (hu : 0 < u) (Hj : u <= j) (hR : Rc A T Z R)
    (hco : CM.NB A J) :
    (Ov A T Z c j u).card <=
      Cp A.card Z.card T.card c j u R J := by
  classical
  let C := Mr T j u
  let F (m : Mc G) := fP A T Z c m.2.1
  let zero := C.filter fun m => m.2.1 = 0
  let fOR (m : Mc G) := if m.2.1 = 0 then ∅ else fD A T Z c m.2.1
  let cross (m : Mc G) := Cf A T Z m.1 m.2.2 c m.2.1
  let markers := cL T j u
  let cOD := zero.sigma F ∪ C.sigma fOR ∪ C.sigma cross ∪ markers.sigma F
  have lift (p : SW G × SW G) (hp : p ∈ Ov A T Z c j u) :
      pE p ∈ cOD := by
    obtain ⟨hp,hCO⟩ := mem_filter.mp hp
    obtain ⟨hm,hf⟩ := mem_sigma.mp (pa A T Z c j u hu p hp)
    let m := (pE p).1
    let f := (pE p).2
    change m ∈ C at hm
    change f ∈ F m at hf
    change (⟨m,f⟩ : Σ _ : Mc G, SW G) ∈ cOD
    simp only [cOD, mem_union, mem_sigma]
    by_cases hz : m.2.1 = 0
    · exact Or.inl (Or.inl (Or.inl ⟨mem_filter.mpr ⟨hm,hz⟩,hf⟩))
    obtain ⟨s,hs,ht⟩ := Finset.not_disjoint_iff.mp hCO
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · refine Or.inl (Or.inl (Or.inr ⟨hm,?_⟩))
      dsimp only [fOR]
      rw [if_neg hz]
      exact mem_filter.mpr ⟨hf,s,mem_inter.mpr ⟨hs,ht⟩⟩
    · exact Or.inl (Or.inr ⟨hm,mem_filter.mpr ⟨hf,Or.inl ⟨s,mem_inter.mpr ⟨hs,ht⟩⟩⟩⟩)
    · exact Or.inl (Or.inr ⟨hm,mem_filter.mpr ⟨hf,Or.inr ⟨s,mem_inter.mpr ⟨ht,hs⟩⟩⟩⟩)
    · exact Or.inr ⟨(mg ..).mpr ⟨hm,s,mem_inter.mpr ⟨hs,ht⟩⟩,hf⟩
  have fIB (C' : Finset (Mc G)) (F' : Mc G -> Finset (SW G))
      {a b : ℕ} (ha : C'.card <= a) (hb : ∀ m ∈ C', (F' m).card <= b) :
      (C'.sigma F').card <= a*b := (cb _ _ hb).trans (Nat.mul_le_mul_right _ ha)
  have hF (m : Mc G) : (F m).card <= Z.card*R^(2*c) :=
    fO A T Z c R m.2.1 hR
  have hC := Ma T j u Hj
  have hz := fIB zero F (zE T j u Hj) (fun m _ => hF m)
  have hm := fIB markers F (ck T j u Hj) (fun m _ => hF m)
  have hf := fIB C fOR hC (b:=T.card*J*R^(2*c)) <| by
    intro m _
    dsimp only [fOR]
    split_ifs with h
    · simp
    · exact cfC A T Z c R J hR hco _ h
  have hx := fIB C cross hC (b:=(2*j)*A.card*R^(2*c)) <| by
    intro m h
    obtain ⟨hM,Hn⟩ := mem_sigma.mp h
    obtain ⟨_,hN⟩ := mem_sigma.mp Hn
    simpa only [cross,(mem_powersetCard.mp hM).2,((mi ..).mp hN).2.1,← two_mul]
      using FO A T Z m.1 m.2.2 c R hR m.2.1
  refine (card_le_card_of_injOn pE lift Pe.injOn).trans ?_
  unfold cOD Cp
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hz hf)) hx)) hm)

theorem cU (A T Z : Finset G) (c j u : ℕ)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u) :
    (iS wv.1 ∪ iS wv.2).card = 2 * j - u := by
  obtain ⟨Hw, Hn⟩ := mem_filter.mp Hw
  obtain ⟨hw, hv⟩ := mem_product.mp Hw
  have HW := cI A T Z c j wv.1 hw
  have Hv := cI A T Z c j wv.2 hv
  have hc := Finset.card_union_add_card_inter (iS wv.1) (iS wv.2)
  omega

theorem bY (A T Z : Finset G) (c j : ℕ)
    (f : (SW G × SW G) -> ℝ) :
    (∑ wv ∈ (sW A T Z c j).product (sW A T Z c j),
      if Disjoint (iS wv.1) (iS wv.2) then 0 else f wv) =
      ∑ u ∈ Finset.Icc 1 j, ∑ wv ∈ oP A T Z c j u, f wv := by
  classical
  unfold oP
  rw [Finset.sum_fiberwise_eq_sum_filter, sum_filter]
  apply sum_congr rfl
  intro wv Hw
  obtain ⟨hw, _⟩ := mem_product.mp Hw
  have hle : (iS wv.1 ∩ iS wv.2).card <= j := by
    calc
      _ <= (iS wv.1).card := card_le_card Finset.inter_subset_left
      _ = j := cI A T Z c j _ hw
  by_cases hdi : Disjoint (iS wv.1) (iS wv.2)
  · have hzero := Finset.disjoint_iff_inter_eq_empty.mp hdi
    simp [hdi, hzero]
  · obtain ⟨t, ht, Ht⟩ := Finset.not_disjoint_iff.mp hdi
    have hpo := card_pos.mpr ⟨t, mem_inter.mpr ⟨ht, Ht⟩⟩
    have hme : (iS wv.1 ∩ iS wv.2).card ∈ Finset.Icc 1 j :=
      mem_Icc.mpr ⟨hpo, hle⟩
    simp only [hdi, hme, ite_false, ite_true]

noncomputable def pT (θ K ρ : ℝ) (c j : ℕ)
    (wv : SW G × SW G) : ℝ :=
  ((K / θ ^ (c + j)) ^ 2 * ρ ^ (iS wv.1 ∪ iS wv.2).card) *
    θ ^ (Sr wv.1 ∪ Sr wv.2).card

theorem BO (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) =
      ∑ u ∈ Finset.Icc 1 j, ∑ wv ∈ oP A T Z c j u, pT θ K ρ c j wv := by
  rw [← bY, Bo,
    Finset.product_eq_sprod, sum_product]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  by_cases hdi : Disjoint (iS w) (iS v) <;>
    simp [oW, pT, hdi]

theorem PU (A T Z : Finset G) (c j u : ℕ)
    {θ ρ : ℝ} (Ht : 0 <= θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u) :
    pT θ K ρ c j wv <= (K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u) := by
  unfold pT
  rw [cU A T Z c j u wv Hw]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg Hr _))
    (pow_le_one₀ Ht hT1)

theorem pj (A T Z : Finset G) (c j u : ℕ)
    {θ : ℝ} (Ht : θ ≠ 0) (K ρ : ℝ)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u)
    (hdi : Disjoint (Sr wv.1) (Sr wv.2)) :
    pT θ K ρ c j wv = K ^ 2 * ρ ^ (2 * j - u) := by
  obtain ⟨hw, hv⟩ := mem_product.mp (mem_filter.mp Hw).1
  unfold pT
  rw [cU A T Z c j u wv Hw, Finset.card_union_of_disjoint hdi,
    CR A T Z c j wv.1 hw, CR A T Z c j wv.2 hv, pow_add]
  field_simp
  simp only [pow_add, pow_two]
  ring

theorem slc {ι : Type v} (I : Finset ι)
    (P : ι -> Prop) [DecidablePred P] (f : ι -> ℝ) (a b : ℝ) (ha : 0 <= a)
    (Hn : ∀ i ∈ I, ¬ P i -> f i <= a) (HB : ∀ i ∈ I, P i -> f i <= b) :
    (∑ i ∈ I, f i) <= (I.card : ℝ) * a + ((I.filter P).card : ℝ) * b := by
  calc
    _ <= ∑ i ∈ I, (a + (if P i then b else 0)) := by
      apply sum_le_sum
      intro i hi
      by_cases hP : P i
      · rw [if_pos hP]
        exact (HB i hi hP).trans (le_add_of_nonneg_left ha)
      · rw [if_neg hP, add_zero]
        exact Hn i hi hP
    _ = _ := by rw [Finset.sum_add_distrib, ← sum_filter]; simp

theorem spS (A T Z : Finset G) (c j u R J : ℕ)
    (hu : 0 < u) (Hj : u <= j) (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ) :
    (∑ wv ∈ oP A T Z c j u, pT θ K ρ c j wv) <=
      ((oR Z.card T.card c j u R : ℝ) * K ^ 2 +
        (Cp A.card Z.card T.card c j u R J : ℝ) *
          (K / θ ^ (c + j)) ^ 2) * ρ ^ (2 * j - u) := by
  classical
  have Hn : 0 <= K ^ 2 * ρ ^ (2 * j - u) := mul_nonneg (sq_nonneg _) (pow_nonneg Hr _)
  have HB : 0 <= (K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg Hr _)
  have hsum := slc (oP A T Z c j u)
    (fun wv => ¬ Disjoint (Sr wv.1) (Sr wv.2))
    (pT θ K ρ c j) (K ^ 2 * ρ ^ (2 * j - u))
    ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) Hn
    (fun wv Hw hdi => (pj A T Z c j u Ht.ne' K ρ wv Hw
      (not_not.mp hdi)).le)
    (fun wv Hw _ => PU A T Z c j u Ht.le hT1 Hr K wv Hw)
  calc
    _ <= (oP A T Z c j u).card * (K ^ 2 * ρ ^ (2 * j - u)) +
        (Ov A T Z c j u).card *
          ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) := hsum
    _ <= (oR Z.card T.card c j u R : ℝ) * (K ^ 2 * ρ ^ (2 * j - u)) +
        (Cp A.card Z.card T.card c j u R J : ℝ) *
          ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ Hn
        exact_mod_cast CV A T Z c j u R hu Hj hR
      · apply mul_le_mul_of_nonneg_right _ HB
        exact_mod_cast cSC A T Z c j u R J hu Hj hR hco
    _ = _ := by ring

theorem oV (A T Z : Finset G) (c j R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) <=
      ∑ u ∈ Finset.Icc 1 j,
        ((oR Z.card T.card c j u R : ℝ) * K ^ 2 +
          (Cp A.card Z.card T.card c j u R J : ℝ) *
            (K / θ ^ (c + j)) ^ 2) * ρ ^ (2 * j - u) := by
  rw [BO]
  apply sum_le_sum
  intro u hu
  exact spS A T Z c j u R J (mem_Icc.mp hu).1
    (mem_Icc.mp hu).2 hR hco Ht hT1 Hr K

noncomputable def Ob (a z m c j R J : ℕ) (θ K ρ : ℝ) : ℝ :=
  K ^ 2 * (R : ℝ) ^ (2 * c) * (2 : ℝ) ^ j *
    (∑ u ∈ Finset.Icc 1 j, ((m : ℝ) * ρ) ^ (2 * j - u)) *
    ((j : ℝ) * z * m + (θ ^ (c + j))⁻¹ ^ 2 *
      ((j : ℝ) * (m : ℝ) ^ 2 * J + 2 * (j : ℝ) ^ 2 * a * m +
        (2 * (j : ℝ) ^ 2 + 1) * z))

theorem OA (a z m c j u R J : ℕ) (θ K ρ : ℝ) :
    ((oR z m c j u R : ℝ) * K ^ 2 +
      (Cp a z m c j u R J : ℝ) * (K / θ ^ (c + j)) ^ 2) *
        ρ ^ (2 * j - u) =
      K ^ 2 * (R : ℝ) ^ (2 * c) * (2 : ℝ) ^ j * ((m : ℝ) * ρ) ^ (2 * j - u) *
        ((j : ℝ) * z * m + (θ ^ (c + j))⁻¹ ^ 2 *
          ((j : ℝ) * (m : ℝ) ^ 2 * J + 2 * (j : ℝ) ^ 2 * a * m +
            (2 * (j : ℝ) ^ 2 + 1) * z)) := by
  simp only [oR, Cp, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_pow, div_eq_mul_inv]
  ring

theorem ov (A T Z : Finset G) (c j R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) <=
      Ob A.card Z.card T.card c j R J θ K ρ := by
  apply (oV A T Z c j R J hR hco Ht hT1 Hr K).trans_eq
  simp_rw [OA]
  unfold Ob
  rw [Finset.mul_sum, Finset.sum_mul]

end EO

section DM

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem MJ (A T Z : Finset G) (c j : ℕ)
    {θ K ρ ρ' : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (hhR : ρ <= ρ')
    (S : Finset G) :
    mM A T Z c j θ K ρ S <= mM A T Z c j θ K ρ' S := by
  unfold mM cS
  apply sum_le_sum
  intro w _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Hr hhR j)
      (div_nonneg hK (pow_nonneg Ht _))
  · exact le_rfl

theorem oD (A T Z : Finset G) (c j : ℕ)
    (θ K : ℝ) {ρ ρ' : ℝ} (Hr : 0 <= ρ) (hhR : ρ <= ρ') (S : Finset G) :
    oM A T Z c j θ K ρ S <= oM A T Z c j θ K ρ' S := by
  unfold oM cS
  apply sum_le_sum
  intro wv _
  split_ifs
  · dsimp only [oW]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Hr hhR _) (sq_nonneg _)
  · exact le_rfl

theorem aG (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ Rx D : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (Hx : ρ <= Rx)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, 0 <= weight i /\ weight i <= K / θ ^ (c + j))
    (HR : oM A T Z c j θ K Rx S <= D) :
    WC.wO I Prod.snd weight ρ <= D :=
  (aw A T Z P V S c j hPA Ht Hv I weight
    hθ hK Hr HB Hw).trans
      ((oD A T Z c j θ K Hr Hx S).trans HR)

theorem ag (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ Rx M : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (Hx : ρ <= Rx)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, weight i <= K / θ ^ (c + j))
    (HR : mM A T Z c j θ K Rx S <= M) :
    bm V ρ (cS I Prod.snd weight) <= M :=
  (aB A T Z P V S c j hPA hST Hv I weight
    Ht hK Hr HB Hw).trans
      ((MJ A T Z c j Ht hK Hr Hx S).trans HR)

end DM

section Ev

open scoped Classical

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem mJ (A T Z : Finset G) (c j R : ℕ)
    (hR : Rc A T Z R)
    {θ K ρ M : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K) (Hr : 0 <= ρ) (hM : 0 < M) :
    bm T θ (fun S => if M < mM A T Z c j θ K ρ S then 1 else 0) <=
      ((Z.card : ℝ) * (R : ℝ) ^ c * K * ((T.card : ℝ) * ρ) ^ j) / M := by
  apply (le_div_iff₀ hM).mpr
  have hm := RS.Sm T Ht.le hT1 (mM A T Z c j θ K ρ) M
    (fun S _ => mz A T Z c j Ht.le hK Hr S)
  simpa only [mul_comm] using hm.trans
    (bj A T Z c j R hR Ht.ne' hK Hr)

theorem oA (A T Z : Finset G) (c j R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ D : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (hD : 0 < D) (K : ℝ) :
    bm T θ (fun S => if D < oM A T Z c j θ K ρ S then 1 else 0) <=
      Ob A.card Z.card T.card c j R J θ K ρ / D := by
  apply (le_div_iff₀ hD).mpr
  have hm := RS.Sm T Ht.le hT1 (oM A T Z c j θ K ρ) D
    (fun S _ => Oa A T Z c j θ K Hr S)
  simpa only [mul_comm] using hm.trans
    (ov A T Z c j R J hR hco Ht hT1 Hr K)

def gF (A T Z : Finset G) (blocks : Finset (ℕ × ℕ))
    (θ K ρ M D : ℝ) (S : Finset G) : Prop :=
  ∃ b ∈ blocks, M < mM A T Z b.1 b.2 θ K ρ S \/
    D < oM A T Z b.1 b.2 θ K ρ S

theorem gl (A T Z : Finset G) (blocks : Finset (ℕ × ℕ))
    (R J : ℕ) (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ K ρ M D : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K)
    (Hr : 0 <= ρ) (hM : 0 < M) (hD : 0 < D) :
    bm T θ (fun S => if gF A T Z blocks θ K ρ M D S then 1 else 0) <=
      ∑ b ∈ blocks,
        (((Z.card : ℝ) * (R : ℝ) ^ b.1 * K * ((T.card : ℝ) * ρ) ^ b.2) / M +
          Ob A.card Z.card T.card b.1 b.2 R J θ K ρ / D) := by
  classical
  let f (b : ℕ × ℕ) (S : Finset G) : ℝ :=
    (if M < mM A T Z b.1 b.2 θ K ρ S then 1 else 0) +
      (if D < oM A T Z b.1 b.2 θ K ρ S then 1 else 0)
  have hf (b : ℕ × ℕ) (S : Finset G) : 0 <= f b S := by
    dsimp [f]
    split_ifs <;> norm_num
  have HN (S : Finset G) (_hS : S ⊆ T) :
      (if gF A T Z blocks θ K ρ M D S then 1 else 0) <= ∑ b ∈ blocks, f b S := by
    by_cases hfa : gF A T Z blocks θ K ρ M D S
    · rw [if_pos hfa]
      obtain ⟨b, hb, HB⟩ := hfa
      have Hn : 1 <= f b S := by
        rcases HB with HB | HB
        · simp only [f, if_pos HB]
          split_ifs <;> norm_num
        · simp only [f, if_pos HB]
          split_ifs <;> norm_num
      exact Hn.trans (Finset.single_le_sum (fun a _ => hf a S) hb)
    · rw [if_neg hfa]
      exact sum_nonneg (fun b _ => hf b S)
  calc
    _ <= bm T θ (fun S => ∑ b ∈ blocks, f b S) :=
      Bm T Ht.le hT1 HN
    _ = ∑ b ∈ blocks, bm T θ (f b) := bs T θ blocks f
    _ <= _ := by
      apply sum_le_sum
      intro b _
      change bm T θ (fun S =>
        (if M < mM A T Z b.1 b.2 θ K ρ S then 1 else 0) +
          (if D < oM A T Z b.1 b.2 θ K ρ S then 1 else 0)) <= _
      rw [ba]
      exact add_le_add (mJ A T Z b.1 b.2 R hR Ht hT1 hK Hr hM)
        (oA A T Z b.1 b.2 R J hR hco Ht hT1 Hr hD K)

end Ev

end GS.OG

end

end

end

