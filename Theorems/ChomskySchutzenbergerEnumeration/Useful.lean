import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.Unamb

/-!
# Useful nonterminals (Euler, proof infrastructure)

A symbol is *productive* if it has a leftmost derivation to a terminal word. A nonterminal is
*useful* if it is reachable from the initial symbol through rules whose right-hand sides are all
productive. For a useful nonterminal of an unambiguous grammar, only finitely many derivations
have a given yield length.
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.D

open TuriMath.ChomskySchutzenbergerEnumeration
open scoped Classical

variable {T : Type} {g : ContextFreeGrammar T}

/-- A symbol is productive if it derives some terminal word. -/
def Prod' (g : ContextFreeGrammar T) (X : Symbol T g.NT) : Prop := ∃ rs w, Der g rs [X] w

inductive Useful (g : ContextFreeGrammar T) : g.NT → Prop
  | init : Useful g g.initial
  | step {B A : g.NT} (r : ContextFreeRule T g.NT) : Useful g B → r ∈ g.rules → r.input = B →
      Symbol.nonterminal A ∈ r.output → (∀ X ∈ r.output, Prod' g X) → Useful g A

lemma prod'_terminal (a : T) : Prod' g (Symbol.terminal a) :=
  ⟨[], [a], .term a .nil⟩

lemma exists_der_of_prod' : ∀ {u : List (Symbol T g.NT)}, (∀ X ∈ u, Prod' g X) →
    ∃ rs w, Der g rs u w
  | [], _ => ⟨[], [], .nil⟩
  | X :: u, h => by
    obtain ⟨rs₁, w₁, h₁⟩ := h X (List.mem_cons_self)
    obtain ⟨rs₂, w₂, h₂⟩ := exists_der_of_prod' (u := u) fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    exact ⟨rs₁ ++ rs₂, w₁ ++ w₂, by simpa using Der.append h₁ h₂⟩

lemma prod'_of_der {rs u w} (h : Der g rs u w) {X} (hX : X ∈ u) : Prod' g X := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hX
  obtain ⟨rs₁, rs₂, w₁, w₂, -, -, -, h2⟩ := Der.split s (X :: t) h
  obtain ⟨rs₃, rs₄, w₃, w₄, -, -, h3, -⟩ := Der.split [X] t (by simpa using h2)
  exact ⟨rs₃, w₃, h3⟩

lemma Useful.prod' (hS : Prod' g (Symbol.nonterminal g.initial)) {A : g.NT} (h : Useful g A) :
    Prod' g (Symbol.nonterminal A) := by
  cases h with
  | init => exact hS
  | step r _ _ _ hA hall => exact hall _ hA

lemma useful_finite : {A : g.NT | Useful g A}.Finite := by
  have hfin : ({g.initial} ∪ ⋃ r ∈ g.rules, {A : g.NT | Symbol.nonterminal A ∈ r.output} : Set g.NT).Finite := by
    refine (Set.finite_singleton _).union (Set.Finite.biUnion (Finset.finite_toSet _) fun r _ => ?_)
    exact (Set.Finite.preimage (f := Symbol.nonterminal) (fun a _ b _ h => by simpa using h)
      (Finset.finite_toSet r.output.toFinset)).subset fun A hA => by simpa using hA
  refine hfin.subset fun A hA => ?_
  cases hA with
  | init => exact Or.inl rfl
  | step r _ hr _ hmem _ => exact Or.inr (Set.mem_biUnion hr hmem)

/-- A useful nonterminal sits inside a derivation from the initial symbol. -/
lemma Useful.ctx (hS : Prod' g (Symbol.nonterminal g.initial)) {A : g.NT} (h : Useful g A) :
    ∃ (p q : List (ContextFreeRule T g.NT)) (wp wq : List T), ∀ rs w,
      Der g rs [Symbol.nonterminal A] w →
        Der g (p ++ rs ++ q) [Symbol.nonterminal g.initial] (wp ++ w ++ wq) := by
  induction h with
  | init => exact ⟨[], [], [], [], fun rs w h => by simpa using h⟩
  | step r hB hr hin hA hall ih =>
    rename_i B A'
    obtain ⟨p', q', wp', wq', hctx⟩ := ih
    obtain ⟨s, t, hst⟩ := List.append_of_mem hA
    obtain ⟨rs₁, w₁, h₁⟩ := exists_der_of_prod' (u := s) fun X hX =>
      hall X (by rw [hst]; exact List.mem_append_left _ hX)
    obtain ⟨rs₂, w₂, h₂⟩ := exists_der_of_prod' (u := t) fun X hX =>
      hall X (by rw [hst]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hX))
    refine ⟨p' ++ r :: rs₁, rs₂ ++ q', wp' ++ w₁, w₂ ++ wq', fun rs w hd => ?_⟩
    have h3 : Der g (rs₁ ++ (rs ++ rs₂)) (s ++ (Symbol.nonterminal A' :: t)) (w₁ ++ (w ++ w₂)) :=
      Der.append h₁ (by simpa using Der.append hd h₂)
    have h4 : Der g (r :: (rs₁ ++ (rs ++ rs₂))) [Symbol.nonterminal r.input] (w₁ ++ (w ++ w₂)) := by
      refine .nt r hr ?_
      rw [hst]
      simpa using h3
    rw [hin] at h4
    have := hctx _ _ h4
    simpa [List.append_assoc] using this

lemma Fin'_of_forall {u : List (Symbol T g.NT)} (h : ∀ X ∈ u, Fin' g [X]) : Fin' g u := by
  induction u with
  | nil => exact Fin'_nil
  | cons X u ih =>
    have := Fin'_append (h X List.mem_cons_self) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))
    simpa using this

lemma Fin'_symbol [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial))
    {A : g.NT} (h : Useful g A) : Fin' g [Symbol.nonterminal A] := by
  obtain ⟨p, q, wp, wq, hctx⟩ := h.ctx hS
  intro k
  have hfin := start_finite hU (k + (wp.length + wq.length))
  let f : List (ContextFreeRule T g.NT) × List T → List (ContextFreeRule T g.NT) × List T :=
    fun x => (p ++ x.1 ++ q, wp ++ x.2 ++ wq)
  refine Set.Finite.of_finite_image (f := f) (hfin.subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, hl⟩, rfl⟩
    refine ⟨hctx _ _ hx, ?_⟩
    simp only [f, List.length_append, hl]; omega
  · rintro ⟨rs₁, w₁⟩ ⟨h₁, _⟩ ⟨rs₂, w₂⟩ ⟨h₂, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have e1' : rs₁ = rs₂ := by simpa using e1
    have e2' : w₁ = w₂ := by simpa using e2
    rw [e1', e2']

/-- The right-hand side of a rule out of a useful nonterminal has finitely many derivations of each length. -/
lemma Fin'_output [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial))
    {A : g.NT} (hA : Useful g A) {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (hin : r.input = A) : Fin' g r.output := by
  by_cases hall : ∀ X ∈ r.output, Prod' g X
  · refine Fin'_of_forall fun X hX => ?_
    cases X with
    | terminal a => exact Fin'_term a Fin'_nil
    | nonterminal B => exact Fin'_symbol hU hS (.step r hA hr hin hX hall)
  · simp only [not_forall] at hall
    obtain ⟨X, hX, hnp⟩ := hall
    intro k
    convert Set.finite_empty
    ext ⟨rs, w⟩
    simp only [CC, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h _
    exact hnp (prod'_of_der h hX)

end TuriMath.ChomskySchutzenbergerEnumeration.D
