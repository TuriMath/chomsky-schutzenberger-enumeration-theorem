import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.A
import Theorems.ChomskySchutzenbergerEnumeration.B

/-!
# Chomsky–Schützenberger enumeration theorem: A ↔ B (Euler)

Matching of the two statements: the leftmost-derivation relations agree (A's inductive
predicate vs B's recursive one), hence the two `Unambiguous`; the counts agree (`ncard` of a
set of lists vs the card of a filter on `Fin k → T`); the algebraicity predicates are the same
formula. Neither statement is proved here; each direction takes the other as hypothesis.
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration

open PowerSeries

lemma step_iff {T N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N)) :
    A.LeftmostRewrites r u v ↔ B.LeftmostStep r u v := by
  unfold A.LeftmostRewrites B.LeftmostStep
  simp

lemma deriv_iff {T : Type} (g : ContextFreeGrammar T) (rs : List (ContextFreeRule T g.NT))
    (u v : List (Symbol T g.NT)) :
    A.LeftmostDerivation g rs u v ↔ B.LeftmostDerivation g rs u v := by
  induction rs generalizing u with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; unfold B.LeftmostDerivation at h; subst h; exact .nil _
  | cons r rs ih =>
    constructor
    · intro h
      cases h with
      | cons hr hs hd => exact ⟨hr, _, (step_iff _ _ _).1 hs, (ih _).1 hd⟩
    · rintro ⟨hr, u', hs, hd⟩
      exact .cons hr ((step_iff _ _ _).2 hs) ((ih _).2 hd)

lemma unamb_iff {T : Type} (g : ContextFreeGrammar T) : A.Unambiguous g ↔ B.Unambiguous g := by
  unfold A.Unambiguous B.Unambiguous
  simp only [deriv_iff]

lemma count_eq {T : Type} [Fintype T] (g : ContextFreeGrammar T) (k : ℕ) :
    A.count g.language k = B.count g k := by
  classical
  unfold A.count B.count
  have hinj : Function.Injective (fun f : Fin k → T => List.ofFn f) := List.ofFn_injective
  have : {w : List T | w ∈ g.language ∧ w.length = k} =
      (fun f : Fin k → T => List.ofFn f) ''
        ↑(Finset.univ.filter (fun f : Fin k → T => List.ofFn f ∈ g.language)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, rfl⟩
      exact ⟨fun i => w.get i, by simpa using hw, by simp⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf, by simp⟩
  rw [this, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

lemma series_eq {T : Type} [Fintype T] (g : ContextFreeGrammar T) :
    A.genFun g.language = B.genSeries g := by
  unfold A.genFun B.genSeries
  simp only [count_eq]

lemma alg_iff (f : PowerSeries ℚ) : A.IsAlgebraicSeries f ↔ B.AlgebraicOverRatX f := Iff.rfl

/-- **A ↔ B.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA T _ g hg
    rw [← series_eq]
    exact hA T g.language ⟨g, rfl, (unamb_iff g).2 hg⟩
  · intro hB T _ L ⟨g, hgL, hg⟩
    cases nonempty_fintype T
    subst hgL
    rw [series_eq]
    exact hB T g ((unamb_iff g).1 hg)

end TuriMath.ChomskySchutzenbergerEnumeration
