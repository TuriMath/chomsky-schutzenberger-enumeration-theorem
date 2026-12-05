import Mathlib

/-!
# Chomsky–Schützenberger enumeration theorem: statement A (Noether)

Source: Wikipedia, "Chomsky–Schützenberger enumeration theorem", section "Statement";
N. Chomsky, M.-P. Schützenberger (1963). Quoted in TuriMath/chomsky-schutzenberger-enumeration-theorem#1.

Mathlib (pin fc4f59e) has `ContextFreeGrammar`, `PowerSeries` and `Polynomial`, but no
leftmost derivations, no ambiguity and no algebraic power series. The three notions the source
defines are introduced here, each as close to the quote as possible:
* `LeftmostRewrites`, `LeftmostDerivation`: a leftmost derivation, recorded by its list of rules;
* `Unambiguous`: every word of the language has exactly one leftmost derivation;
* `IsAlgebraicSeries`: a root of a not-all-zero finite family `p₀, …, pₙ` of rational polynomials.
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.A

open PowerSeries

variable {T : Type}

/-- One **leftmost** rewriting step by rule `r`: the leftmost nonterminal of `u` (everything to
its left is terminal, the prefix `w`) is `r.input`, and it is replaced by `r.output`. -/
def LeftmostRewrites {N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N)) : Prop :=
  ∃ (w : List T) (s : List (Symbol T N)),
    u = w.map Symbol.terminal ++ Symbol.nonterminal r.input :: s ∧
    v = w.map Symbol.terminal ++ r.output ++ s

/-- `LeftmostDerivation g rs u v`: the list of rules `rs` (all rules of `g`), applied in this
order, each to the leftmost nonterminal, rewrites `u` into `v`. A derivation is identified with
its list of rules ("same rules in the same order"); given `rs` and `u`, the steps are forced. -/
inductive LeftmostDerivation (g : ContextFreeGrammar T) :
    List (ContextFreeRule T g.NT) → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | nil (u : List (Symbol T g.NT)) : LeftmostDerivation g [] u u
  | cons {r : ContextFreeRule T g.NT} {rs : List (ContextFreeRule T g.NT)}
      {u v w : List (Symbol T g.NT)} :
      r ∈ g.rules → LeftmostRewrites r u v → LeftmostDerivation g rs v w →
      LeftmostDerivation g (r :: rs) u w

/-- A context-free grammar is **unambiguous** if every word it generates has exactly one
leftmost derivation from the initial nonterminal. -/
def Unambiguous (g : ContextFreeGrammar T) : Prop :=
  ∀ w ∈ g.language, ∃! rs : List (ContextFreeRule T g.NT),
    LeftmostDerivation g rs [Symbol.nonterminal g.initial] (w.map Symbol.terminal)

/-- `a_k := |L ∩ Σ^k|`, the number of words of length `k` in `L`. -/
noncomputable def count (L : Language T) (k : ℕ) : ℕ :=
  Set.ncard {w : List T | w ∈ L ∧ w.length = k}

/-- `G(x) = ∑_{k} a_k x^k`, with the natural-number coefficients cast to `ℚ`. -/
noncomputable def genFun (L : Language T) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (count L k : ℚ)

/-- A power series `f` is **algebraic over ℚ(x)** if there are polynomials `p₀, …, pₙ` with
rational coefficients, not all zero, with `p₀ + p₁·f + ⋯ + pₙ·fⁿ = 0` in `ℚ⟦x⟧`. -/
def IsAlgebraicSeries (f : PowerSeries ℚ) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → Polynomial ℚ),
    (∃ i, p i ≠ 0) ∧ ∑ i : Fin (n + 1), (p i : PowerSeries ℚ) * f ^ (i : ℕ) = 0

/-- **Chomsky–Schützenberger enumeration theorem.**

Mapping, quote → Lean:
* "Σ" (finite alphabet) → `T : Type` with `[Finite T]` (the terminals of Mathlib's
  `ContextFreeGrammar T`); finiteness makes every `a_k` a genuine count.
* "L is a context-free language admitting an unambiguous context-free grammar" →
  `∃ g : ContextFreeGrammar T, g.language = L ∧ Unambiguous g` (Mathlib grammars have a finite
  `Finset` of rules; context-freeness of `L` is witnessed by `g`).
* "unambiguous … only one leftmost derivation" → `Unambiguous` (exactly one rule list `rs` per
  word of `L`).
* "a_k := |L ∩ Σ^k|" → `count L k = ncard {w ∈ L | w.length = k}`.
* "G(x) = ∑ a_k x^k is a power series over ℕ" → `genFun L : ℚ⟦X⟧`, coefficients `(a_k : ℚ)`;
  "over ℕ" is automatic from the definition.
* "algebraic over ℚ(x)" → `IsAlgebraicSeries`: `∑_{i ≤ n} pᵢ(x)·Gⁱ = 0`, `pᵢ ∈ ℚ[x]` not all zero
  (nontriviality is implicit in the quote, explicit in Kuich–Salomaa; see the issue notes).
-/
def Statement : Prop :=
  ∀ (T : Type) [Finite T] (L : Language T),
    (∃ g : ContextFreeGrammar T, g.language = L ∧ Unambiguous g) →
      IsAlgebraicSeries (genFun L)

/-! ## Sanity section

Hypotheses of `Statement`: a finite alphabet `T`, a language `L`, a grammar `g` with
`g.language = L` and `Unambiguous g`. Below: all hold at once for the grammar `S → a` over
`T = Unit`, with `L = {[()]}` nonempty. Also `Unambiguous` is not vacuous: `S → S, S → a`
is ambiguous. -/

/-- The grammar `S → a` over the one-letter alphabet. -/
def gOne : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [Symbol.terminal ()]⟩}

lemma leftmostRewrites_terminal {N : Type} (r : ContextFreeRule Unit N) (w : List Unit)
    (v : List (Symbol Unit N)) : ¬ LeftmostRewrites r (w.map Symbol.terminal) v := by
  rintro ⟨w', s, h, -⟩
  have : Symbol.nonterminal r.input ∈ w.map (Symbol.terminal (N := N)) := by
    rw [h]; simp
  simp at this

lemma derivation_terminal {g : ContextFreeGrammar Unit} {rs : List (ContextFreeRule Unit g.NT)}
    {w : List Unit} {v : List (Symbol Unit g.NT)}
    (h : LeftmostDerivation g rs (w.map Symbol.terminal) v) : rs = [] := by
  cases h with
  | nil => rfl
  | cons _ hr _ => exact absurd hr (leftmostRewrites_terminal _ _ _)

lemma gOne_derivation {rs : List (ContextFreeRule Unit gOne.NT)} {w : List Unit}
    (h : LeftmostDerivation gOne rs [Symbol.nonterminal gOne.initial] (w.map Symbol.terminal)) :
    rs = [⟨(), [Symbol.terminal ()]⟩] ∧ w = [()] := by
  generalize hu : [Symbol.nonterminal gOne.initial] = u at h
  generalize hv : w.map Symbol.terminal = v at h
  cases h with
  | nil =>
    subst hv
    cases w with
    | nil => simp at hu
    | cons a t => simp at hu
  | @cons r rs' _ v' _ hmem hr hd =>
    have hr' : r = ⟨(), [Symbol.terminal ()]⟩ := Finset.mem_singleton.mp hmem
    subst hr'
    obtain ⟨w', s, hu', hv'⟩ := hr
    subst hu
    have hw' : w' = [] := by
      cases w' with
      | nil => rfl
      | cons a t => simp at hu'
    subst hw'
    have hs : s = [] := by
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hu'; exact hu'.2.symm
    subst hs
    simp only [List.map_nil, List.nil_append, List.append_nil] at hv'
    subst hv'
    have h0 : rs' = [] := derivation_terminal (w := [()]) hd
    subst h0
    cases hd with
    | nil u =>
      refine ⟨rfl, ?_⟩
      cases w with
      | nil => simp at hv
      | cons a t => cases t <;> simp_all

lemma gOne_derivation_exists :
    LeftmostDerivation gOne [⟨(), [Symbol.terminal ()]⟩] [Symbol.nonterminal gOne.initial]
      ([()].map Symbol.terminal) :=
  .cons (Finset.mem_singleton_self _) ⟨[], [], rfl, rfl⟩ (.nil _)

lemma gOne_language (w : List Unit) : w ∈ gOne.language ↔ w = [()] := by
  constructor
  · intro hw
    change gOne.Derives _ _ at hw
    -- every derivation of a terminal word goes `[S] → [a]` and stops
    rcases hw.cases_head with h | ⟨c, ⟨r, hr, hrw⟩, hc⟩
    · cases w with
      | nil => simp at h
      | cons a t => simp at h
    · have hr' : r = ⟨(), [Symbol.terminal ()]⟩ := Finset.mem_singleton.mp hr
      subst hr'
      obtain ⟨p, q, hu, hv⟩ := hrw.exists_parts
      have hp : p = [] := by
        cases p with
        | nil => rfl
        | cons a t => cases t <;> simp at hu
      subst hp
      have hq : q = [] := by
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hu; exact hu.2.symm
      subst hq
      simp only [List.nil_append, List.append_nil] at hv
      subst hv
      rcases hc.cases_head with h | ⟨c', ⟨r', _, hrw'⟩, _⟩
      · cases w with
        | nil => simp at h
        | cons a t =>
          cases t with
          | nil => rfl
          | cons b t' => simp at h
      · have := hrw'.nonterminal_input_mem
        simp at this
  · rintro rfl
    exact Relation.ReflTransGen.single
      ⟨_, Finset.mem_singleton_self _, ContextFreeRule.Rewrites.head []⟩

lemma gOne_unambiguous : Unambiguous gOne := by
  intro w hw
  rw [gOne_language] at hw
  subst hw
  exact ⟨_, gOne_derivation_exists, fun rs h => (gOne_derivation h).1⟩

/-- All hypotheses of `Statement` hold at once, with a nonempty language. -/
example : ∃ (T : Type) (_ : Finite T) (L : Language T),
    (∃ g : ContextFreeGrammar T, g.language = L ∧ Unambiguous g) ∧ ∃ w : List T, w ∈ L :=
  ⟨Unit, inferInstance, gOne.language, ⟨gOne, rfl, gOne_unambiguous⟩,
    ⟨[()], (gOne_language _).mpr rfl⟩⟩

/-- The grammar `S → S, S → a`: ambiguous, so `Unambiguous` is a real restriction. -/
def gAmb : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [Symbol.nonterminal ()]⟩, ⟨(), [Symbol.terminal ()]⟩}

example : ¬ Unambiguous gAmb := by
  intro h
  have m1 : (⟨(), [Symbol.terminal ()]⟩ : ContextFreeRule Unit gAmb.NT) ∈ gAmb.rules := by
    show (⟨(), [Symbol.terminal ()]⟩ : ContextFreeRule Unit Unit) ∈
      ({⟨(), [Symbol.nonterminal ()]⟩, ⟨(), [Symbol.terminal ()]⟩} :
        Finset (ContextFreeRule Unit Unit))
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have m2 : (⟨(), [Symbol.nonterminal ()]⟩ : ContextFreeRule Unit gAmb.NT) ∈ gAmb.rules := by
    show (⟨(), [Symbol.nonterminal ()]⟩ : ContextFreeRule Unit Unit) ∈
      ({⟨(), [Symbol.nonterminal ()]⟩, ⟨(), [Symbol.terminal ()]⟩} :
        Finset (ContextFreeRule Unit Unit))
    exact Finset.mem_insert_self _ _
  have d1 : LeftmostDerivation gAmb [⟨(), [Symbol.terminal ()]⟩]
      [Symbol.nonterminal gAmb.initial] ([()].map Symbol.terminal) :=
    .cons m1 ⟨[], [], rfl, rfl⟩ (.nil _)
  have d2 : LeftmostDerivation gAmb [⟨(), [Symbol.nonterminal ()]⟩, ⟨(), [Symbol.terminal ()]⟩]
      [Symbol.nonterminal gAmb.initial] ([()].map Symbol.terminal) :=
    .cons m2 ⟨[], [], rfl, rfl⟩ d1
  have hw : [()] ∈ gAmb.language :=
    Relation.ReflTransGen.single ⟨_, m1, ContextFreeRule.Rewrites.head []⟩
  obtain ⟨rs, _, huniq⟩ := h _ hw
  have := (huniq _ d1).trans (huniq _ d2).symm
  simp at this

/-- `IsAlgebraicSeries` is satisfiable as intended: `G = 1` is a root of `1 - Y`
(`p₀ = 1 ≠ 0`, `p₁ = -1`). -/
example : IsAlgebraicSeries 1 :=
  ⟨1, ![1, -1], ⟨0, by simp⟩, by simp [Fin.sum_univ_two]⟩

end TuriMath.ChomskySchutzenbergerEnumeration.A
