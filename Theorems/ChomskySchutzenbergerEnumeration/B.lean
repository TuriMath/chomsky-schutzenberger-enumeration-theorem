import Mathlib

/-!
# Chomsky–Schützenberger enumeration theorem — statement B (Gauss)

Source (Wikipedia, "Chomsky–Schützenberger enumeration theorem", §Statement; original:
Chomsky–Schützenberger 1963):

> If L is a context-free language admitting an unambiguous context-free grammar, and
> a_k := |L ∩ Σ^k| is the number of words of length k in L, then G(x) = ∑_{k=0}^∞ a_k x^k is a
> power series over ℕ that is algebraic over ℚ(x).

## Mapping, one line per part of the quote

* "Σ" (a finite alphabet)                → `T : Type` with `[Fintype T]`.
* "context-free grammar"                 → Mathlib's `ContextFreeGrammar T` (finite `Finset` of rules).
* "L is a context-free language"         → `L = g.language`, so we quantify over `g` directly.
* "leftmost derivation" (from the issue) → `B.LeftmostStep r u v`: `u = p ++ [A] ++ q` where `p`
  consists of terminals only (so `A` is the leftmost nonterminal), `A = r.input`, and
  `v = p ++ r.output ++ q`; a derivation is the *list of rules used, in order*
  (`B.LeftmostDerivation g rs u v`, every rule taken from `g.rules`).
* "two derivations are the same if same rules in same order" → derivations are compared as
  `List (ContextFreeRule T g.NT)`.
* "unambiguous: every word has exactly one leftmost derivation" → `B.Unambiguous g`:
  for every `w ∈ g.language`, `∃! rs, LeftmostDerivation g rs [initial] (w.map terminal)`.
* "a_k := |L ∩ Σ^k|"                     → `B.count g k` = number of functions `f : Fin k → T`
  with `List.ofFn f ∈ g.language` (words of length k are exactly the `Fin k → T` tuples).
* "G(x) = ∑ a_k x^k", cast to ℚ           → `B.genSeries g = PowerSeries.mk (fun k => (count g k : ℚ))`.
* "algebraic over ℚ(x): p_0 + p_1 f + ⋯ + p_n fⁿ = 0, p_i ∈ ℚ[x]" → `B.AlgebraicOverRatX f`:
  `∃ n, ∃ p : Fin (n+1) → ℚ[X], (∃ i, p i ≠ 0) ∧ ∑ i, (p i : ℚ⟦X⟧) * f ^ (i : ℕ) = 0`.
  The "not all zero" clause is the standard nontriviality left implicit by the quote
  (see the notes on the issue).
* "is a power series over ℕ"             → automatic: the coefficients are casts of `ℕ`.
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.B

open PowerSeries

/-- One leftmost rewriting step with rule `r`: the leftmost nonterminal of `u` is `r.input`,
and it is replaced by `r.output`. `p` is the (all-terminal) prefix before it. -/
def LeftmostStep {T N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N)) : Prop :=
  ∃ (p : List T) (q : List (Symbol T N)),
    u = p.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ q ∧
    v = p.map Symbol.terminal ++ r.output ++ q

/-- `LeftmostDerivation g rs u v`: applying the rules of `rs` in order, each to the leftmost
nonterminal, takes `u` to `v`; every rule is a rule of `g`. -/
def LeftmostDerivation {T : Type} (g : ContextFreeGrammar T) :
    List (ContextFreeRule T g.NT) → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | [], u, v => u = v
  | r :: rs, u, v => r ∈ g.rules ∧ ∃ u', LeftmostStep r u u' ∧ LeftmostDerivation g rs u' v

/-- A grammar is unambiguous if every word of its language has exactly one leftmost derivation
(as a list of rules) from the initial nonterminal. -/
def Unambiguous {T : Type} (g : ContextFreeGrammar T) : Prop :=
  ∀ w ∈ g.language, ∃! rs : List (ContextFreeRule T g.NT),
    LeftmostDerivation g rs [Symbol.nonterminal g.initial] (w.map Symbol.terminal)

open Classical in
/-- `a_k`: the number of words of length `k` in the language, counted as `k`-tuples of letters. -/
noncomputable def count {T : Type} [Fintype T] (g : ContextFreeGrammar T) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin k → T => List.ofFn f ∈ g.language)).card

/-- `G(x) = ∑ a_k x^k`, with the natural-number coefficients cast to `ℚ`. -/
noncomputable def genSeries {T : Type} [Fintype T] (g : ContextFreeGrammar T) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => (count g k : ℚ)

/-- `f` is algebraic over `ℚ(x)`: `p_0 + p_1 f + ⋯ + p_n fⁿ = 0` for polynomials
`p_0, …, p_n ∈ ℚ[x]`, not all zero. -/
def AlgebraicOverRatX (f : ℚ⟦X⟧) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → Polynomial ℚ),
    (∃ i, p i ≠ 0) ∧ ∑ i, ((p i : Polynomial ℚ) : ℚ⟦X⟧) * f ^ (i : ℕ) = 0

/-- **Chomsky–Schützenberger enumeration theorem.** For every unambiguous context-free grammar
over a finite alphabet, the length generating function of its language is algebraic over `ℚ(x)`. -/
def Statement : Prop :=
  ∀ (T : Type) [Fintype T] (g : ContextFreeGrammar T), Unambiguous g → AlgebraicOverRatX (genSeries g)

/-! ## Sanity section -/

section Sanity

/-- Grammar `S → a` over the one-letter alphabet `Unit`. Its language is `{a}`. -/
def gA : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [Symbol.terminal ()]⟩}

lemma gA_derivation : LeftmostDerivation gA [⟨(), [Symbol.terminal ()]⟩]
    [Symbol.nonterminal gA.initial] ([()].map Symbol.terminal) := by
  refine ⟨Finset.mem_singleton_self _, _, ⟨[], [], rfl, rfl⟩, rfl⟩

lemma gA_mem : [()] ∈ gA.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  exact Relation.ReflTransGen.single
    ⟨⟨(), [Symbol.terminal ()]⟩, Finset.mem_singleton_self _, ContextFreeRule.Rewrites.head []⟩

/-- Hypotheses can hold: the empty-rule grammar is (vacuously) unambiguous. -/
example : Unambiguous ({ NT := Unit, initial := (), rules := ∅ } : ContextFreeGrammar Unit) := by
  intro w hw
  exfalso
  rw [ContextFreeGrammar.mem_language_iff] at hw
  rcases Relation.ReflTransGen.cases_head hw with h | ⟨_, ⟨r, hr, _⟩, _⟩
  · cases w <;> simp at h
  · simp at hr

/-- A concrete leftmost derivation exists in `gA`, for the word `a`. -/
example : ∃ rs, LeftmostDerivation gA rs [Symbol.nonterminal gA.initial] ([()].map Symbol.terminal) :=
  ⟨_, gA_derivation⟩

/-- Uniqueness half of unambiguity for `gA` (`S → a`): any leftmost derivation of a word from
`S` is the one-rule derivation `[S → a]`. -/
example (w : List Unit) (rs : List (ContextFreeRule Unit gA.NT))
    (h : LeftmostDerivation gA rs [Symbol.nonterminal gA.initial] (w.map Symbol.terminal)) :
    rs = [⟨(), [Symbol.terminal ()]⟩] := by
  match rs, h with
  | [], h =>
    cases w with
    | nil => simp [LeftmostDerivation] at h
    | cons _ _ => simp [LeftmostDerivation] at h
  | r :: rs', ⟨hr, u', ⟨p, q, h1, h2⟩, hrest⟩ =>
    have hr' : r = ⟨(), [Symbol.terminal ()]⟩ := Finset.mem_singleton.mp hr
    subst hr'
    have hp : p = [] ∧ q = [] := by
      cases p with
      | nil => exact ⟨rfl, (by simpa using h1 : _ ∧ q = []).2⟩
      | cons _ _ => simp at h1
    obtain ⟨rfl, rfl⟩ := hp
    simp at h2
    subst h2
    match rs', hrest with
    | [], _ => rfl
    | r2 :: _, ⟨_, _, ⟨p2, q2, h3, _⟩, _⟩ =>
      exfalso
      cases p2 with
      | nil => simp at h3
      | cons _ t => cases t <;> simp at h3

/-- A leftmost step really must hit the *leftmost* nonterminal: over `S → a` with two
nonterminals `[S, S]`, rewriting the second one is not a leftmost step. -/
example : ¬ LeftmostStep (⟨(), [Symbol.terminal ()]⟩ : ContextFreeRule Unit Unit)
    [Symbol.nonterminal (), Symbol.nonterminal ()]
    [Symbol.nonterminal (), Symbol.terminal ()] := by
  rintro ⟨p, q, h1, h2⟩
  cases p with
  | nil => simp at h1 h2
  | cons _ _ => simp at h1

/-- The algebraicity notion is not trivial: it is witnessed by `G = x` (from `x - G = 0`),
which is the generating function of the language `{a}`. -/
example : AlgebraicOverRatX (PowerSeries.X : ℚ⟦X⟧) := by
  refine ⟨1, ![Polynomial.X, -1], ⟨1, by simp⟩, ?_⟩
  simp [Fin.sum_univ_two]

/-- Concrete check of `count`: there is exactly one word of length 0 over any alphabet in the
language `{ε}` given by `S → ε`; here, `a_0 = 1`. -/
example : count ({ NT := Unit, initial := (), rules := {⟨(), []⟩} } : ContextFreeGrammar Unit) 0
    = 1 := by
  unfold count
  rw [Finset.card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff]
  simp only [List.ofFn_zero, List.map_nil]
  exact Relation.ReflTransGen.single
    ⟨⟨(), []⟩, Finset.mem_singleton_self _, ContextFreeRule.Rewrites.head []⟩

/-- Concrete check of `count` for `gA` (`S → a`): `a_1 = 1`, the single word `a`. -/
example : 1 ≤ count gA 1 := by
  unfold count
  apply Finset.card_pos.mpr
  refine ⟨fun _ => (), ?_⟩
  simpa using gA_mem

end Sanity

end TuriMath.ChomskySchutzenbergerEnumeration.B
