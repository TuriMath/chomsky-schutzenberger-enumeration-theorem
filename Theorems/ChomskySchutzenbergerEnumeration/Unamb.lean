import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.Count

/-!
# Unambiguity and the counting series (Euler, proof infrastructure)
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.D

open TuriMath.ChomskySchutzenbergerEnumeration
open scoped Classical

variable {T : Type} {g : ContextFreeGrammar T}

lemma ld_derives {rs u v} (h : A.LeftmostDerivation g rs u v) : g.Derives u v := by
  induction h with
  | nil u => exact Relation.ReflTransGen.refl
  | cons hr hs _ ih =>
    obtain ⟨p, s, h1, h2⟩ := hs
    refine Relation.ReflTransGen.head ⟨_, hr, ?_⟩ ih
    rw [ContextFreeRule.rewrites_iff]
    exact ⟨p.map Symbol.terminal, s, by simpa using h1, by simpa using h2⟩

lemma der_mem_language {rs w} (h : Der g rs [Symbol.nonterminal g.initial] w) :
    w ∈ g.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  exact ld_derives (ld_of_der h)

lemma start_unique (hU : A.Unambiguous g) {rs₁ rs₂ w}
    (h₁ : Der g rs₁ [Symbol.nonterminal g.initial] w)
    (h₂ : Der g rs₂ [Symbol.nonterminal g.initial] w) : rs₁ = rs₂ :=
  (hU w (der_mem_language h₁)).unique (ld_of_der h₁) (ld_of_der h₂)

lemma start_finite [Finite T] (hU : A.Unambiguous g) : Fin' g [Symbol.nonterminal g.initial] := by
  intro k
  refine Set.Finite.of_finite_image (f := Prod.snd) ?_ ?_
  · refine (List.finite_length_eq T k).subset ?_
    rintro _ ⟨z, ⟨_, hl⟩, rfl⟩
    exact hl
  · rintro ⟨rs₁, w₁⟩ ⟨h₁, _⟩ ⟨rs₂, w₂⟩ ⟨h₂, _⟩ e
    simp only at e h₁ h₂
    subst e
    simp [start_unique hU h₁ h₂]

lemma count_eq (hU : A.Unambiguous g) (k : ℕ) :
    A.count g.language k = (CC g [Symbol.nonterminal g.initial] k).ncard := by
  unfold A.count
  have hinj : Set.InjOn Prod.snd (CC g [Symbol.nonterminal g.initial] k) := by
    rintro ⟨rs₁, w₁⟩ ⟨h₁, _⟩ ⟨rs₂, w₂⟩ ⟨h₂, _⟩ e
    simp only at e h₁ h₂
    subst e
    simp [start_unique hU h₁ h₂]
  rw [← hinj.ncard_image]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hw, hl⟩
    obtain ⟨rs, hrs, -⟩ := hU w hw
    exact ⟨(rs, w), ⟨der_of_ld hrs w rfl, hl⟩, rfl⟩
  · rintro ⟨⟨rs, w'⟩, ⟨h, hl⟩, rfl⟩
    exact ⟨der_mem_language h, hl⟩

lemma genFun_eq (hU : A.Unambiguous g) :
    A.genFun g.language =
      PowerSeries.map (Nat.castRingHom ℚ) (Phi g [Symbol.nonterminal g.initial]) := by
  ext k
  simp [A.genFun, Phi, count_eq hU]

end TuriMath.ChomskySchutzenbergerEnumeration.D
