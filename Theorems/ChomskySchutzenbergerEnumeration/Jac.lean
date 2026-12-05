import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.System

/-!
# The constant term of the Jacobian is nilpotent (Euler, proof infrastructure)
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.D

open TuriMath.ChomskySchutzenbergerEnumeration
open scoped Classical

variable {T : Type} {g : ContextFreeGrammar T}

instance : Finite (Ix g) := useful_finite.to_subtype

lemma cc_Ser {A : Ix g} (h : PowerSeries.constantCoeff (Ser g A) ≠ 0) :
    ∃ rs, Der g rs [Symbol.nonterminal A.1] [] := by
  have h0 : (CC g [Symbol.nonterminal A.1] 0).ncard ≠ 0 := by
    intro h0
    apply h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Ser, Phi, h0]
  obtain ⟨⟨rs, w⟩, hd, hl⟩ := Set.nonempty_of_ncard_ne_zero h0
  have : w = [] := List.length_eq_zero_iff.mp hl
  subst this
  exact ⟨rs, hd⟩

lemma cc_Q {u : List (Symbol T g.NT)}
    (h : PowerSeries.constantCoeff (MvPolynomial.aeval (Ser g) (Q g u)) ≠ 0) :
    ∃ rs, Der g rs u [] := by
  induction u with
  | nil => exact ⟨[], .nil⟩
  | cons X u ih =>
    rw [Q_cons, map_mul, map_mul] at h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
    obtain ⟨rs', h2'⟩ := ih h2
    cases X with
    | terminal a =>
      exfalso; apply h1
      simp [fac, algebraMap_X]
    | nonterminal B =>
      by_cases hB : Useful g B
      · simp only [fac, hB, dite_true, MvPolynomial.aeval_X] at h1
        obtain ⟨rs, h3⟩ := cc_Ser (A := ⟨B, hB⟩) h1
        exact ⟨rs ++ rs', by simpa using Der.append h3 h2'⟩
      · exfalso; apply h1; simp [fac, hB]

lemma cc_dQ (B : Ix g) {u : List (Symbol T g.NT)}
    (h : PowerSeries.constantCoeff
      (MvPolynomial.aeval (Ser g) (MvPolynomial.pderiv B (Q g u))) ≠ 0) :
    ∃ u₁ u₂, u = u₁ ++ Symbol.nonterminal B.1 :: u₂ ∧ ∃ rs, Der g rs (u₁ ++ u₂) [] := by
  induction u with
  | nil => simp [Q] at h
  | cons X u ih =>
    rw [Q_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add, map_mul,
      map_mul, map_mul, map_mul] at h
    by_cases h1 : PowerSeries.constantCoeff (MvPolynomial.aeval (Ser g) (fac g X)) *
        PowerSeries.constantCoeff (MvPolynomial.aeval (Ser g) (MvPolynomial.pderiv B (Q g u))) = 0
    · rw [h1, zero_add] at h
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.mp h
      -- the factor `Q g u` is nullable and `X` is the marked nonterminal
      obtain ⟨rs, hrs⟩ := cc_Q (by simpa using h2)
      cases X with
      | terminal a => simp [fac] at h3
      | nonterminal C =>
        by_cases hC : Useful g C
        · simp only [fac, hC, dite_true, MvPolynomial.pderiv_X] at h3
          have hCB : (⟨C, hC⟩ : Ix g) = B := by
            by_contra hne
            apply h3
            simp [Pi.single_apply, Ne.symm hne]
          refine ⟨[], u, ?_, rs, by simpa using hrs⟩
          rw [← hCB]; rfl
        · simp [fac, hC] at h3
    · obtain ⟨h2, h3⟩ := mul_ne_zero_iff.mp h1
      obtain ⟨u₁, u₂, rfl, rs', h4⟩ := ih h3
      cases X with
      | terminal a => exfalso; apply h2; simp [fac, algebraMap_X]
      | nonterminal C =>
        by_cases hC : Useful g C
        · simp only [fac, hC, dite_true, MvPolynomial.aeval_X] at h2
          obtain ⟨rs, h5⟩ := cc_Ser (A := ⟨C, hC⟩) h2
          refine ⟨Symbol.nonterminal C :: u₁, u₂, rfl, rs ++ rs', ?_⟩
          simpa using Der.append h5 h4
        · exfalso; apply h2; simp [fac, hC]

/-- Edge relation between useful nonterminals: `A` has a rule whose right-hand side is `B`
surrounded by nullable symbols. -/
def Edge (g : ContextFreeGrammar T) (A B : Ix g) : Prop :=
  ∃ r ∈ g.rules, r.input = A.1 ∧ ∃ u₁ u₂, r.output = u₁ ++ Symbol.nonterminal B.1 :: u₂ ∧
    ∃ rs, Der g rs (u₁ ++ u₂) []

/-- The constant term of the Jacobian. -/
noncomputable def Nmat (g : ContextFreeGrammar T) : Matrix (Ix g) (Ix g) ℚ :=
  Matrix.of fun A B => PowerSeries.constantCoeff
    (MvPolynomial.aeval (Ser g) (MvPolynomial.pderiv B (Pol g A)))

lemma Nmat_edge {A B : Ix g} (h : Nmat g A B ≠ 0) : Edge g A B := by
  simp only [Nmat, Matrix.of_apply, Pol, map_sum] at h
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hr, hin⟩ := Finset.mem_filter.mp hr
  obtain ⟨u₁, u₂, hu, hd⟩ := cc_dQ B hne
  exact ⟨r, hr, hin, u₁, u₂, hu, hd⟩

/-- Context: `A ⇒⁺ p … q` with `B` in the middle and nothing but nullable material around. -/
def Loop (g : ContextFreeGrammar T) (A B : Ix g) : Prop :=
  ∃ p q : List (ContextFreeRule T g.NT), p ≠ [] ∧ ∀ rs w,
    Der g rs [Symbol.nonterminal B.1] w → Der g (p ++ rs ++ q) [Symbol.nonterminal A.1] w

lemma Edge.loop {A B : Ix g} (h : Edge g A B) : Loop g A B := by
  obtain ⟨r, hr, hin, u₁, u₂, hu, rs0, hd⟩ := h
  obtain ⟨rs₁, rs₂, w₁, w₂, -, hw, h1, h2⟩ := Der.split u₁ u₂ hd
  have hw1 : w₁ = [] := (List.append_eq_nil_iff.mp hw.symm).1
  have hw2 : w₂ = [] := (List.append_eq_nil_iff.mp hw.symm).2
  subst hw1; subst hw2
  refine ⟨r :: rs₁, rs₂, by simp, fun rs w hB => ?_⟩
  have h3 : Der g (rs₁ ++ (rs ++ rs₂)) (u₁ ++ (Symbol.nonterminal B.1 :: u₂)) ([] ++ (w ++ [])) :=
    Der.append h1 (by simpa using Der.append hB h2)
  have h4 : Der g (r :: (rs₁ ++ (rs ++ rs₂))) [Symbol.nonterminal r.input] w := by
    refine .nt r hr ?_
    rw [hu]
    simpa using h3
  rw [hin] at h4
  simpa [List.append_assoc] using h4

lemma Loop.trans {A B C : Ix g} (h₁ : Loop g A B) (h₂ : Loop g B C) : Loop g A C := by
  obtain ⟨p₁, q₁, hp₁, h₁⟩ := h₁
  obtain ⟨p₂, q₂, hp₂, h₂⟩ := h₂
  refine ⟨p₁ ++ p₂, q₂ ++ q₁, by simp [hp₁], fun rs w h => ?_⟩
  have := h₁ _ _ (h₂ rs w h)
  simpa [List.append_assoc] using this

lemma transGen_loop {A B : Ix g} (h : Relation.TransGen (Edge g) A B) : Loop g A B := by
  induction h with
  | single h => exact h.loop
  | tail _ h ih => exact ih.trans h.loop

lemma loop_irrefl [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial))
    (A : Ix g) : ¬ Loop g A A := by
  rintro ⟨p, q, hp, hd⟩
  obtain ⟨rs0, w0, h0⟩ := A.2.prod' hS
  let f : ℕ → List (ContextFreeRule T g.NT) := fun n => Nat.rec rs0 (fun _ x => p ++ x ++ q) n
  have hf : ∀ n, Der g (f n) [Symbol.nonterminal A.1] w0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact hd _ _ ih
  have hlen : ∀ n, (f n).length < (f (n + 1)).length := by
    intro n
    show (f n).length < (p ++ f n ++ q).length
    have : 0 < p.length := List.length_pos_iff.mpr hp
    simp only [List.length_append]; omega
  have hmono : StrictMono (fun n => (f n).length) := strictMono_nat_of_lt_succ hlen
  have hinj : Function.Injective (fun n => (f n, w0)) := by
    intro m n e
    have : f m = f n := (Prod.mk.inj e).1
    exact hmono.injective (by simp [this])
  have hinf : (CC g [Symbol.nonterminal A.1] w0.length).Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun n => ⟨hf n, rfl⟩
  exact hinf (Fin'_symbol hU hS A.2 _)

/-- height: number of nonterminals reachable by a nonempty chain of edges. -/
lemma Nmat_pow_eq_zero [Fintype (Ix g)] [Finite T] (hU : A.Unambiguous g) (hS : Prod' g (Symbol.nonterminal g.initial)) :
    IsNilpotent (Nmat g) := by
  let ht : Ix g → ℕ := fun A => (Finset.univ.filter fun B => Relation.TransGen (Edge g) A B).card
  have hlt : ∀ A B, Edge g A B → ht B < ht A := by
    intro A B hAB
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨B, ?_, ?_⟩
      · simp [Relation.TransGen.single hAB]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hBB
        exact loop_irrefl hU hS B (transGen_loop hBB)
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      exact Relation.TransGen.head hAB hC
  have key : ∀ n A B, (Nmat g ^ n) A B ≠ 0 → ht B + n ≤ ht A := by
    intro n
    induction n with
    | zero =>
      intro A B h
      by_cases hAB : A = B
      · subst hAB; simp
      · simp [Matrix.one_apply, hAB] at h
    | succ n ih =>
      intro A B h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := hlt A C (Nmat_edge (left_ne_zero_of_mul hC))
      have h2 := ih C B (right_ne_zero_of_mul hC)
      omega
  refine ⟨Fintype.card (Ix g) + 1, ?_⟩
  ext A B
  by_contra hne
  have := key _ A B hne
  have h3 : ht A ≤ Fintype.card (Ix g) := Finset.card_le_univ _
  simp only [Matrix.zero_apply] at hne
  omega

end TuriMath.ChomskySchutzenbergerEnumeration.D
