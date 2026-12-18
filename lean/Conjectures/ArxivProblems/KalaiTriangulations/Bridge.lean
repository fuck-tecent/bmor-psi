import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagher

namespace KalaiBridge

open EarIntersectingTriangulations

def ValidChord (n : ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)

def ValidTri (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ T, ValidChord n c) ∧
  (∀ c ∈ T, ∀ d ∈ T, ¬ ((c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨
    (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2))) ∧ T.card = n - 3

def decode {n : ℕ} (c : Chord n) : ℕ × ℕ := (c.lo.val, c.hi.val)

def chord {n : ℕ} (c : ℕ × ℕ) (h : ValidChord n c) : Chord n where
  lo := ⟨c.1, by rcases h with ⟨h₁,h₂,h₃⟩; omega⟩
  hi := ⟨c.2, h.2.1⟩
  lo_add_pair_le := h.1
  hi_add_succ_lt := by rcases h with ⟨h₁,h₂,h₃⟩; dsimp; omega

@[simp] theorem decode_chord {n : ℕ} (c : ℕ × ℕ) (h : ValidChord n c) :
    decode (chord c h) = c := by cases c; rfl

def chordEmbedding {n : ℕ} (T : Finset (ℕ × ℕ))
    (hT : ∀ c ∈ T, ValidChord n c) : {c // c ∈ T} ↪ Chord n where
  toFun c := chord c.val (hT c.val c.property)
  inj' a b h := Subtype.ext (by simpa using congrArg decode h)

def encode {n : ℕ} (T : Finset (ℕ × ℕ))
    (hT : ∀ c ∈ T, ValidChord n c) : Finset (Chord n) :=
  T.attach.map (chordEmbedding T hT)

@[simp] theorem encode_card {n : ℕ} (T : Finset (ℕ × ℕ))
    (hT : ∀ c ∈ T, ValidChord n c) : (encode T hT).card = T.card := by
  simp [encode]

theorem mem_encode_iff {n : ℕ} (T : Finset (ℕ × ℕ))
    (hT : ∀ c ∈ T, ValidChord n c) (d : Chord n) :
    d ∈ encode T hT ↔ decode d ∈ T := by
  classical
  constructor
  · intro hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hd
    exact c.property
  · intro hd
    apply Finset.mem_map.mpr
    refine ⟨⟨decode d, hd⟩, Finset.mem_attach _ _, ?_⟩
    cases d with
    | mk lo hi h₁ h₂ => rfl

def triangulation {n : ℕ} (T : Finset (ℕ × ℕ)) (hT : ValidTri n T) :
    Triangulation n := by
  refine ⟨encode T hT.1, ?_, ?_⟩
  · simpa using hT.2.2
  · intro c hc d hd
    have hc' := (mem_encode_iff T hT.1 c).mp hc
    have hd' := (mem_encode_iff T hT.1 d).mp hd
    exact hT.2.1 (decode c) hc' (decode d) hd'

theorem triangulation_injective {n : ℕ} (F : Finset (Finset (ℕ × ℕ)))
    (hF : ∀ T ∈ F, ValidTri n T) :
    Function.Injective (fun T : {T // T ∈ F} => triangulation T.val (hF T.val T.property)) := by
  classical
  intro A B h
  have hval : encode A.val (hF A.val A.property).1 =
      encode B.val (hF B.val B.property).1 :=
    congrArg (fun t : Triangulation n => t.val) h
  apply Subtype.ext
  apply Finset.ext
  intro c
  constructor
  · intro hc
    let d := chord c ((hF A.val A.property).1 c hc)
    have hd : d ∈ (triangulation A.val (hF A.val A.property)).val :=
      (mem_encode_iff _ _ d).mpr (by simpa [d] using hc)
    change d ∈ encode A.val (hF A.val A.property).1 at hd
    rw [hval] at hd
    simpa [d] using (mem_encode_iff _ _ d).mp hd
  · intro hc
    let d := chord c ((hF B.val B.property).1 c hc)
    have hd : d ∈ (triangulation B.val (hF B.val B.property)).val :=
      (mem_encode_iff _ _ d).mpr (by simpa [d] using hc)
    change d ∈ encode B.val (hF B.val B.property).1 at hd
    rw [← hval] at hd
    simpa [d] using (mem_encode_iff _ _ d).mp hd

theorem frozen_of_bound
    (bound : ∀ n : ℕ, 4 ≤ n → ∀ F : Finset (Triangulation n),
      KalaiMeagher.Intersecting F → F.card ≤ catalan (n - 3)) :
    ∀ n : ℕ, 4 ≤ n → ∀ F : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ F, ValidTri n T) →
      (∀ T ∈ F, ∀ S ∈ F, (T ∩ S).Nonempty) → F.card ≤ catalan (n - 3) := by
  classical
  intro n hn F hF hmeet
  let f := fun T : {T // T ∈ F} => triangulation T.val (hF T.val T.property)
  let G := F.attach.image f
  have hG : KalaiMeagher.Intersecting G := by
    intro A hA B hB hne
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c, hc⟩ := hmeet T.val T.property S.val S.property
    obtain ⟨hcT, hcS⟩ := Finset.mem_inter.mp hc
    let d := chord c ((hF T.val T.property).1 c hcT)
    refine ⟨d, ?_, ?_⟩
    · exact (mem_encode_iff _ _ d).mpr (by simpa [d] using hcT)
    · exact (mem_encode_iff _ _ d).mpr (by simpa [d] using hcS)
  have hcard : G.card = F.card := by
    dsimp [G]
    rw [Finset.card_image_of_injective _ (triangulation_injective F hF)]
    exact Finset.card_attach
  rw [← hcard]
  exact bound n hn G hG

end KalaiBridge

theorem KalaiBridge.frozen
    (bound : ∀ n : ℕ, 4 ≤ n → ∀ F : Finset (EarIntersectingTriangulations.Triangulation n),
      KalaiMeagher.Intersecting F → F.card ≤ catalan (n - 3)) : (by
  classical
  exact
    ∀ n : ℕ, 4 ≤ n → ∀ F : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ F, (∀ c ∈ T, c.1+2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n-1)) ∧
    (∀ c ∈ T, ∀ d ∈ T, ¬ ((c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2))) ∧ T.card = n-3) →
    (∀ T ∈ F, ∀ S ∈ F, (T ∩ S).Nonempty) → F.card ≤ catalan (n-3)) :=
  KalaiBridge.frozen_of_bound bound

