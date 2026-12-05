import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.Useful

/-!
# The polynomial system of an unambiguous grammar (Euler, proof infrastructure)

Variables: the useful nonterminals. For each, `Ser A` (the length series of its leftmost
derivations) satisfies `Ser A = Pol A (Ser)`.
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.D

open TuriMath.ChomskySchutzenbergerEnumeration
open scoped Classical

variable {T : Type} (g : ContextFreeGrammar T)

/-- Index type: the useful nonterminals. -/
abbrev Ix : Type := {A : g.NT // Useful g A}

noncomputable def fac : Symbol T g.NT → MvPolynomial (Ix g) (Polynomial ℚ)
  | .terminal _ => MvPolynomial.C Polynomial.X
  | .nonterminal B => if h : Useful g B then MvPolynomial.X ⟨B, h⟩ else 0

noncomputable def Q (u : List (Symbol T g.NT)) : MvPolynomial (Ix g) (Polynomial ℚ) :=
  (u.map (fac g)).prod

noncomputable def Pol (A : Ix g) : MvPolynomial (Ix g) (Polynomial ℚ) :=
  ∑ r ∈ g.rules.filter (fun r => r.input = A.1), Q g r.output

noncomputable def Ser (A : Ix g) : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) (Phi g [Symbol.nonterminal A.1])

variable {g}

lemma algebraMap_X : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = PowerSeries.X := by
  show PowerSeries.map (algebraMap ℚ ℚ) ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) = _
  simp [Polynomial.coe_X]

lemma Q_cons (X : Symbol T g.NT) (u) : Q g (X :: u) = fac g X * Q g u := by
  simp [Q]

lemma fin_of_useful [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial))
    {u : List (Symbol T g.NT)} (h : ∀ B, Symbol.nonterminal B ∈ u → Useful g B) : Fin' g u := by
  refine Fin'_of_forall fun X hX => ?_
  cases X with
  | terminal a => exact Fin'_term a Fin'_nil
  | nonterminal B => exact Fin'_symbol hU hS (h B hX)

lemma eval_Q [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial))
    {u : List (Symbol T g.NT)} (h : ∀ B, Symbol.nonterminal B ∈ u → Useful g B) :
    MvPolynomial.aeval (Ser g) (Q g u) = PowerSeries.map (Nat.castRingHom ℚ) (Phi g u) := by
  induction u with
  | nil => simp [Q, Phi_nil]
  | cons X u ih =>
    have ih' := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    rw [Q_cons, map_mul, ih']
    cases X with
    | terminal a =>
      simp [fac, Phi_term, algebraMap_X]
    | nonterminal B =>
      have hB := h B List.mem_cons_self
      have hfin1 : Fin' g [Symbol.nonterminal B] := Fin'_symbol hU hS hB
      have hfin2 : Fin' g u := fin_of_useful hU hS fun C hC => h C (List.mem_cons_of_mem _ hC)
      have : Symbol.nonterminal B :: u = [Symbol.nonterminal B] ++ u := rfl
      rw [this, Phi_append hfin1 hfin2, map_mul]
      simp [fac, hB, Ser]

lemma Phi_eq_zero {u : List (Symbol T g.NT)} (h : ∃ X ∈ u, ¬ Prod' g X) : Phi g u = 0 := by
  obtain ⟨X, hX, hnp⟩ := h
  ext k
  simp only [Phi, PowerSeries.coeff_mk, map_zero]
  have : CC g u k = ∅ := by
    ext ⟨rs, w⟩
    simp only [CC, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h _
    exact hnp (prod'_of_der h hX)
  rw [this, Set.ncard_empty]

lemma Q_eq_zero (hS : Prod' g (Symbol.nonterminal g.initial))
    {u : List (Symbol T g.NT)} (h : ∃ X ∈ u, ¬ Prod' g X) : Q g u = 0 := by
  obtain ⟨X, hX, hnp⟩ := h
  cases X with
  | terminal a => exact absurd (prod'_terminal a) hnp
  | nonterminal B =>
    have : ¬ Useful g B := fun hB => hnp (hB.prod' hS)
    unfold Q
    refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hX, ?_⟩)
    simp [fac, this]

theorem system_eq [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial))
    (A : Ix g) : Ser g A = MvPolynomial.aeval (Ser g) (Pol g A) := by
  have hfin : ∀ r ∈ g.rules, r.input = A.1 → Fin' g r.output :=
    fun r hr hin => Fin'_output hU hS A.2 hr hin
  rw [show Ser g A = PowerSeries.map (Nat.castRingHom ℚ) (Phi g [Symbol.nonterminal A.1]) from rfl,
    Phi_nt A.1 hfin, map_sum]
  unfold Pol
  rw [map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr, hin⟩ := Finset.mem_filter.mp hr
  by_cases hall : ∀ X ∈ r.output, Prod' g X
  · rw [eval_Q hU hS]
    intro B hB
    exact .step r A.2 hr hin hB hall
  · simp only [not_forall] at hall
    rw [Q_eq_zero hS (by simpa using hall), Phi_eq_zero (by simpa using hall)]
    simp

end TuriMath.ChomskySchutzenbergerEnumeration.D
