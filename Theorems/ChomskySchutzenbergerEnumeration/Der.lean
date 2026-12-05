import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.A

/-!
# Leftmost derivations by first-symbol recursion (Euler, proof infrastructure)

`Der g rs u w`: the rule list `rs` applied leftmost to the sentential form `u` yields the
terminal word `w`. Equivalent to `A.LeftmostDerivation g rs u (w.map terminal)`.
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.D

open TuriMath.ChomskySchutzenbergerEnumeration

variable {T : Type}

inductive Der (g : ContextFreeGrammar T) :
    List (ContextFreeRule T g.NT) → List (Symbol T g.NT) → List T → Prop
  | nil : Der g [] [] []
  | term {rs u w} (a : T) : Der g rs u w → Der g rs (Symbol.terminal a :: u) (a :: w)
  | nt {rs u w} (r : ContextFreeRule T g.NT) : r ∈ g.rules → Der g rs (r.output ++ u) w →
      Der g (r :: rs) (Symbol.nonterminal r.input :: u) w

variable {g : ContextFreeGrammar T}

lemma Der.append_terminals (p : List T) {rs u w} (h : Der g rs u w) :
    Der g rs (p.map Symbol.terminal ++ u) (p ++ w) := by
  induction p with
  | nil => simpa using h
  | cons a p ih => exact .term a ih

lemma Der.of_terminals (w : List T) : Der g [] (w.map Symbol.terminal) w := by
  simpa using Der.append_terminals (g := g) w Der.nil

lemma Der.peel_terminals (p : List T) {rs} {y : List (Symbol T g.NT)} {w}
    (h : Der g rs (p.map Symbol.terminal ++ y) w) : ∃ w', w = p ++ w' ∧ Der g rs y w' := by
  induction p generalizing w with
  | nil => exact ⟨w, rfl, by simpa using h⟩
  | cons a p ih =>
    simp only [List.map_cons, List.cons_append] at h
    cases h with
    | term _ h' =>
      obtain ⟨w', rfl, h''⟩ := ih h'
      exact ⟨w', rfl, h''⟩

lemma ld_cons_terminal (a : T) {rs u v} (hd : A.LeftmostDerivation g rs u v) :
    A.LeftmostDerivation g rs (Symbol.terminal a :: u) (Symbol.terminal a :: v) := by
  induction hd with
  | nil u => exact .nil _
  | cons hr hs _ ih =>
    obtain ⟨p, s, h1, h2⟩ := hs
    refine .cons hr ⟨a :: p, s, ?_, ?_⟩ ih
    · simp [h1]
    · simp [h2]

lemma ld_of_der {rs u w} (h : Der g rs u w) : A.LeftmostDerivation g rs u (w.map Symbol.terminal) := by
  induction h with
  | nil => exact .nil _
  | term a _ ih => simpa using ld_cons_terminal a ih
  | nt r hr _ ih => exact .cons hr ⟨[], _, rfl, rfl⟩ ih

lemma der_of_ld {rs u v} (h : A.LeftmostDerivation g rs u v) :
    ∀ w, v = w.map Symbol.terminal → Der g rs u w := by
  induction h with
  | nil u => intro w hw; subst hw; exact Der.of_terminals w
  | cons hr hs _ ih =>
    intro w hw
    obtain ⟨p, s, h1, h2⟩ := hs
    have h3 := ih w hw
    subst h2
    rw [List.append_assoc] at h3
    obtain ⟨w', rfl, h4⟩ := Der.peel_terminals p h3
    subst h1
    exact Der.append_terminals p (.nt _ hr (by simpa using h4))

lemma ld_iff_der {rs u w} :
    A.LeftmostDerivation g rs u (w.map Symbol.terminal) ↔ Der g rs u w :=
  ⟨fun h => der_of_ld h w rfl, ld_of_der⟩

lemma Der.append {rs₁ rs₂ u v w₁ w₂} (h₁ : Der g rs₁ u w₁) (h₂ : Der g rs₂ v w₂) :
    Der g (rs₁ ++ rs₂) (u ++ v) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | term a _ ih => exact .term a ih
  | nt r hr _ ih =>
    simp only [List.cons_append]
    refine .nt r hr ?_
    simpa [List.append_assoc] using ih

lemma Der.split {rs} {w : List T} (u v : List (Symbol T g.NT)) (h : Der g rs (u ++ v) w) :
    ∃ rs₁ rs₂ w₁ w₂, rs = rs₁ ++ rs₂ ∧ w = w₁ ++ w₂ ∧ Der g rs₁ u w₁ ∧ Der g rs₂ v w₂ := by
  generalize hx : u ++ v = x at h
  induction h generalizing u with
  | nil =>
    have hu : u = [] := (List.append_eq_nil_iff.mp hx).1
    have hv : v = [] := (List.append_eq_nil_iff.mp hx).2
    subst hu; subst hv
    exact ⟨[], [], [], [], rfl, rfl, .nil, .nil⟩
  | term a _ ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at hx
      subst hx
      exact ⟨[], _, [], _, rfl, rfl, .nil, .term a ‹_›⟩
    | cons s u' =>
      simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨rfl, hx⟩ := hx
      obtain ⟨rs₁, rs₂, w₁, w₂, rfl, rfl, h1, h2⟩ := ih u' hx
      exact ⟨rs₁, rs₂, a :: w₁, w₂, rfl, rfl, .term a h1, h2⟩
  | nt r hr _ ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at hx
      subst hx
      exact ⟨[], _, [], _, rfl, rfl, .nil, .nt r hr ‹_›⟩
    | cons s u' =>
      simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨rfl, hx⟩ := hx
      obtain ⟨rs₁, rs₂, w₁, w₂, rfl, rfl, h1, h2⟩ := ih (r.output ++ u') (by simp [hx])
      exact ⟨r :: rs₁, rs₂, w₁, w₂, rfl, rfl, .nt r hr h1, h2⟩

lemma Der.yield_unique {rs u w w'} (h : Der g rs u w) (h' : Der g rs u w') : w = w' := by
  induction h generalizing w' with
  | nil => cases h'; rfl
  | term a _ ih => cases h' with | term _ h'' => rw [ih h'']
  | nt r hr _ ih => cases h' with | nt _ _ h'' => exact ih h''

lemma Der.nt_inv {A rs u w} (h : Der g rs (Symbol.nonterminal A :: u) w) :
    ∃ r rs', r.input = A ∧ r ∈ g.rules ∧ rs = r :: rs' ∧ Der g rs' (r.output ++ u) w := by
  generalize hx : Symbol.nonterminal A :: u = x at h
  cases h with
  | nil => simp at hx
  | term a _ => simp at hx
  | nt r hr h' =>
    simp only [List.cons.injEq, Symbol.nonterminal.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨r, _, rfl, hr, rfl, h'⟩

/-- Derivations are prefix-free: the rule list of a derivation of `u` determines the derivation. -/
lemma Der.prefix_free {rs rs' a b u w w'} (h : Der g rs u w) (h' : Der g rs' u w')
    (e : rs ++ a = rs' ++ b) : rs = rs' := by
  induction h generalizing rs' w' a b with
  | nil => cases h'; rfl
  | term c _ ih => cases h' with | term _ h'' => exact ih h'' e
  | nt r hr _ ih =>
    obtain ⟨r', rs'', hin, hr', rfl, h''⟩ := Der.nt_inv h'
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [ih h'' e]

end TuriMath.ChomskySchutzenbergerEnumeration.D
