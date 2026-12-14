import Conjectures.LonelyRunner.TenOpenFaceCompression.Small
import Conjectures.LonelyRunner.TenOpenFaceCompression.BadSmall

namespace TFace
open scoped Classical
noncomputable section

def Result (f : Run) (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10))
    (v : Option ℕ × ℕ) : Prop :=
  Spec h a φ S v.1 v.2 ∧
  if S = ∅ then v.1 = some 0 ∧ v.2 = 1
  else if ∃ i ∈ S, d h a i ≤ cap S.card then Small f h a φ S v.1 v.2
  else if S.card ≤ 9 then v.2 = 1 ∧ ∃ k, seek h (score h a φ S) k ∧ v.1 = some k
  else v.2 = 1 ∧ (Gap h a φ S v.1 ∨ Dense h a φ S v.1)

private lemma changeRun {f g : Run} {h : ℕ} {a : Fin 10 → ℕ} {φ : Fin 10 → ℚ}
    {S : Finset (Fin 10)} {v : Option ℕ × ℕ}
    (hv : Result f h a φ S v)
    (he : ∀ n ψ (T : Finset (Fin 10)), T.card < S.card → f n a ψ T = g n a ψ T) :
    Result g h a φ S v := by
  unfold Result at *
  refine ⟨hv.1,?_⟩
  have b := hv.2
  split_ifs at * <;> try assumption
  obtain ⟨i,hi,hd,hw⟩ := b
  refine ⟨i,hi,hd,?_⟩
  have hfg (z : ℕ) : f (h / d h a i) a (fun j => x h a φ j z) (S.erase i) =
      g (h / d h a i) a (fun j => x h a φ j z) (S.erase i) :=
    he _ _ _ (Finset.card_erase_lt_of_mem hi)
  dsimp only at hw ⊢
  simpa only [hfg] using hw

def Large : Prop :=
  ∀ (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)),
    0 < h → S.card = 10 → (∀ i ∈ S, cap S.card < d h a i) →
      ∃ out, Spec h a φ S out 1 ∧ (Gap h a φ S out ∨ Dense h a φ S out)

private lemma step (hl : Large) (f : Run) (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ)
    (S : Finset (Fin 10)) (hh : 0 < h)
    (ih : ∀ n ψ (T : Finset (Fin 10)), 0 < n → T.card < S.card →
      Spec n a ψ T (f n a ψ T).1 (f n a ψ T).2) :
    ∃ v, Result f h a φ S v := by
  by_cases he : S = ∅
  · subst S
    exact ⟨(some 0,1), by simp [Result,Spec,ok,lim,hh]; exact ⟨0,hh⟩⟩
  by_cases hs : ∃ i ∈ S, d h a i ≤ cap S.card
  · obtain ⟨out,count,sp,sm⟩ := small f h a φ S hh ih hs
    exact ⟨(out,count),sp,by simpa only [he,hs,↓reduceIte] using sm⟩
  have hd (i : Fin 10) (hi : i ∈ S) := lt_of_not_ge (fun e => hs ⟨i,hi,e⟩)
  by_cases hc : S.card ≤ 9
  · obtain ⟨out,sp,hk⟩ := badSmall h a φ S hh hc hd
    exact ⟨(out,1),sp,by simp only [he,hs,hc,↓reduceIte]; exact ⟨trivial,hk⟩⟩
  · have bound : S.card ≤ 10 := by simpa using Finset.card_le_univ S
    obtain ⟨out,sp,hk⟩ := hl h a φ S hh (by omega) hd
    exact ⟨(out,1),sp,by simp only [he,hs,hc,↓reduceIte]; exact ⟨trivial,hk⟩⟩

theorem build (hl : Large) (r : ℕ) : ∃ f : Run,
    ∀ h a φ (S : Finset (Fin 10)), 0 < h → S.card < r → Result f h a φ S (f h a φ S) := by
  induction r with
  | zero => exact ⟨fun _ _ _ _ => (none,0), fun _ _ _ _ _ hr => by omega⟩
  | succ r ih =>
    obtain ⟨f,hf⟩ := ih
    have aux (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10)) :
        ∃ v, (S.card < r → f h a φ S = v) ∧
        (0 < h → S.card < r+1 → Result f h a φ S v) := by
      by_cases he : 0 < h ∧ S.card = r
      · obtain ⟨v,hv⟩ := step hl f h a φ S he.1
          (fun n ψ T hn ht => (hf n a ψ T hn (ht.trans_eq he.2)).1)
        exact ⟨v, fun ht => by omega, fun _ _ => hv⟩
      · exact ⟨f h a φ S, fun _ => rfl, fun hh hr => hf _ _ _ _ hh (by omega)⟩
    choose g hg hg' using aux
    exact ⟨g,fun h a φ S hh hr => changeRun (hg' h a φ S hh hr)
      (fun n ψ T ht => hg n a ψ T (by omega))⟩
end
end TFace
