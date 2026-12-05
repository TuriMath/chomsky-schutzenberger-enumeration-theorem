import Mathlib
import Theorems.ChomskySchutzenbergerEnumeration.Der

/-!
# Counting leftmost derivations by yield length (Euler, proof infrastructure)
-/

namespace TuriMath.ChomskySchutzenbergerEnumeration.D

open TuriMath.ChomskySchutzenbergerEnumeration
open scoped Classical

variable {T : Type} {g : ContextFreeGrammar T}

/-- Pairs (rule list, yield) of the leftmost derivations of `u` with yield of length `k`. -/
def CC (g : ContextFreeGrammar T) (u : List (Symbol T g.NT)) (k : ℕ) :
    Set (List (ContextFreeRule T g.NT) × List T) :=
  {p | Der g p.1 u p.2 ∧ p.2.length = k}

noncomputable def Phi (g : ContextFreeGrammar T) (u : List (Symbol T g.NT)) : PowerSeries ℕ :=
  PowerSeries.mk fun k => (CC g u k).ncard

/-- every `CC g u k` is finite. -/
def Fin' (g : ContextFreeGrammar T) (u : List (Symbol T g.NT)) : Prop := ∀ k, (CC g u k).Finite

lemma CC_nil (k : ℕ) : CC g [] k = if k = 0 then {([], [])} else ∅ := by
  ext ⟨rs, w⟩
  by_cases hk : k = 0
  · subst hk
    simp only [CC, Set.mem_ofPred_eq, ite_true, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hl⟩
      cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨.nil, rfl⟩
  · simp only [CC, Set.mem_ofPred_eq, hk, ite_false, Set.mem_empty_iff_false, iff_false, not_and]
    intro h hl
    cases h; simp at hl; exact hk hl.symm

lemma Phi_nil : Phi g [] = 1 := by
  ext k
  simp only [Phi, PowerSeries.coeff_mk, CC_nil, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma Fin'_nil : Fin' g [] := by
  intro k; rw [CC_nil]; split_ifs <;> simp

lemma CC_term (a : T) (u : List (Symbol T g.NT)) (k : ℕ) :
    CC g (Symbol.terminal a :: u) (k + 1) =
      (fun p => (p.1, a :: p.2)) '' CC g u k := by
  ext ⟨rs, w⟩
  simp only [CC, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hl⟩
    cases h with
    | term _ h' => exact ⟨rs, _, ⟨h', by simpa using hl⟩, rfl, rfl⟩
  · rintro ⟨rs', w', ⟨h, hl⟩, rfl, rfl⟩
    exact ⟨.term a h, by simp [hl]⟩

lemma CC_term_zero (a : T) (u : List (Symbol T g.NT)) :
    CC g (Symbol.terminal a :: u) 0 = ∅ := by
  ext ⟨rs, w⟩
  simp only [CC, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h hl
  cases h with
  | term _ h' => simp at hl

lemma Fin'_term (a : T) {u : List (Symbol T g.NT)} (h : Fin' g u) :
    Fin' g (Symbol.terminal a :: u) := by
  intro k
  cases k with
  | zero => rw [CC_term_zero]; exact Set.finite_empty
  | succ k => rw [CC_term]; exact (h k).image _

lemma Phi_term (a : T) (u : List (Symbol T g.NT)) :
    Phi g (Symbol.terminal a :: u) = PowerSeries.X * Phi g u := by
  ext k
  cases k with
  | zero => simp [Phi, CC_term_zero]
  | succ k =>
    simp only [Phi, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, CC_term]
    exact Set.ncard_image_of_injective _ (fun x y h => by
      simpa [Prod.ext_iff] using h)

/-- concatenation of (rule list, yield) pairs. -/
def app (x y : List (ContextFreeRule T g.NT) × List T) :
    List (ContextFreeRule T g.NT) × List T := (x.1 ++ y.1, x.2 ++ y.2)

lemma app_inj {u v : List (Symbol T g.NT)} {x x' y y'}
    (hx : Der g x.1 u x.2) (hx' : Der g x'.1 u x'.2)
    (hy : Der g y.1 v y.2) (hy' : Der g y'.1 v y'.2)
    (e : app x y = app x' y') : x = x' ∧ y = y' := by
  simp only [app, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have h1 : x.1 = x'.1 := Der.prefix_free hx hx' e1
  have h2 : x.2 = x'.2 := Der.yield_unique hx (h1 ▸ hx')
  have h3 : y.1 = y'.1 := by rw [h1] at e1; exact List.append_cancel_left e1
  have h4 : y.2 = y'.2 := by rw [h2] at e2; exact List.append_cancel_left e2
  exact ⟨Prod.ext h1 h2, Prod.ext h3 h4⟩

lemma mem_CC_append (u v : List (Symbol T g.NT)) (k : ℕ) (z) :
    z ∈ CC g (u ++ v) k ↔ ∃ p ∈ Finset.HasAntidiagonal.antidiagonal k, ∃ x ∈ CC g u p.1,
      ∃ y ∈ CC g v p.2, z = app x y := by
  constructor
  · rintro ⟨h, hl⟩
    obtain ⟨rs₁, rs₂, w₁, w₂, e1, e2, h1, h2⟩ := Der.split u v h
    refine ⟨(w₁.length, w₂.length), ?_, (rs₁, w₁), ⟨h1, rfl⟩, (rs₂, w₂), ⟨h2, rfl⟩,
      Prod.ext e1 e2⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp only [e2, List.length_append] at hl
    exact hl
  · rintro ⟨p, hp, x, ⟨hx, hxl⟩, y, ⟨hy, hyl⟩, rfl⟩
    refine ⟨Der.append hx hy, ?_⟩
    simp only [app, List.length_append, hxl, hyl]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp

lemma Fin'_append {u v : List (Symbol T g.NT)} (hu : Fin' g u) (hv : Fin' g v) :
    Fin' g (u ++ v) := by
  intro k
  have : CC g (u ++ v) k ⊆ ⋃ p ∈ Finset.HasAntidiagonal.antidiagonal k, (fun q => app q.1 q.2) '' (CC g u p.1 ×ˢ CC g v p.2) := by
    intro z hz
    obtain ⟨p, hp, x, hx, y, hy, rfl⟩ := (mem_CC_append u v k z).mp hz
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, (x, y), ⟨hx, hy⟩, rfl⟩
  refine Set.Finite.subset ?_ this
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => ((hu _).prod (hv _)).image _

lemma Phi_append {u v : List (Symbol T g.NT)} (hu : Fin' g u) (hv : Fin' g v) :
    Phi g (u ++ v) = Phi g u * Phi g v := by
  ext k
  rw [PowerSeries.coeff_mul]
  simp only [Phi, PowerSeries.coeff_mk]
  let FU : ℕ → Finset _ := fun i => (hu i).toFinset
  let FV : ℕ → Finset _ := fun j => (hv j).toFinset
  have hset : CC g (u ++ v) k = ↑((Finset.HasAntidiagonal.antidiagonal k).biUnion fun p =>
      ((FU p.1) ×ˢ (FV p.2)).image fun q => app q.1 q.2) := by
    ext z
    rw [mem_CC_append]
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, FU, FV,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨p, hp, x, hx, y, hy, hz⟩
      exact ⟨p, hp, (x, y), ⟨hx, hy⟩, hz.symm⟩
    · rintro ⟨p, hp, q, ⟨hx, hy⟩, hz⟩
      exact ⟨p, hp, q.1, hx, q.2, hy, hz.symm⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_image_of_injOn, Finset.card_product]
    · simp only [FU, FV, Set.ncard_eq_toFinset_card _ (hu _), Set.ncard_eq_toFinset_card _ (hv _)]
    · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, FU, FV,
        Set.Finite.mem_toFinset] at hxy hxy'
      have := app_inj hxy.1.1 hxy'.1.1 hxy.2.1 hxy'.2.1 e
      simp [this.1, this.2]
  · intro p hp p' hp' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image, Finset.mem_product, FU, FV, Set.Finite.mem_toFinset] at hz hz'
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
    obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, e⟩ := hz'
    have := app_inj hx.1 hx'.1 hy.1 hy'.1 e.symm
    obtain ⟨rfl, rfl⟩ := this
    apply hne
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'
    have : p.1 = p'.1 := hx.2.symm.trans hx'.2
    ext <;> simp only at * <;> omega


lemma mem_CC_nt (A : g.NT) (k : ℕ) (z) :
    z ∈ CC g [Symbol.nonterminal A] k ↔
      ∃ r ∈ g.rules, r.input = A ∧ ∃ x ∈ CC g r.output k, z = (r :: x.1, x.2) := by
  constructor
  · rintro ⟨h, hl⟩
    obtain ⟨r, rs', hin, hr, e, h'⟩ := Der.nt_inv h
    refine ⟨r, hr, hin, (rs', z.2), ⟨by simpa using h', hl⟩, Prod.ext e rfl⟩
  · rintro ⟨r, hr, rfl, x, ⟨hx, hxl⟩, rfl⟩
    exact ⟨.nt r hr (by simpa using hx), hxl⟩

lemma Fin'_nt (A : g.NT) (h : ∀ r ∈ g.rules, r.input = A → Fin' g r.output) :
    Fin' g [Symbol.nonterminal A] := by
  intro k
  have : CC g [Symbol.nonterminal A] k ⊆
      ⋃ r ∈ g.rules.filter (fun r => r.input = A),
        (fun x : List (ContextFreeRule T g.NT) × List T => (r :: x.1, x.2)) '' CC g r.output k := by
    intro z hz
    obtain ⟨r, hr, hin, x, hx, rfl⟩ := (mem_CC_nt A k z).mp hz
    simp only [Set.mem_iUnion]
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hin⟩, x, hx, rfl⟩
  refine Set.Finite.subset ?_ this
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun r hr =>
    ((h r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2) k).image _

lemma Phi_nt (A : g.NT) (h : ∀ r ∈ g.rules, r.input = A → Fin' g r.output) :
    Phi g [Symbol.nonterminal A] = ∑ r ∈ g.rules.filter (fun r => r.input = A), Phi g r.output := by
  ext k
  rw [map_sum (PowerSeries.coeff k)]
  simp only [Phi, PowerSeries.coeff_mk]
  have hF : ∀ r ∈ g.rules.filter (fun r => r.input = A), (CC g r.output k).Finite := fun r hr =>
    h r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2 k
  have hset : CC g [Symbol.nonterminal A] k = ↑((g.rules.filter (fun r => r.input = A)).attach.biUnion
      fun r => ((hF r.1 r.2).toFinset).image
        (fun x : List (ContextFreeRule T g.NT) × List T => (r.1 :: x.1, x.2))) := by
    ext z
    rw [mem_CC_nt]
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Set.Finite.mem_toFinset, Subtype.exists, Finset.mem_filter]
    constructor
    · rintro ⟨r, hr, hin, x, hx, rfl⟩
      exact ⟨r, ⟨hr, hin⟩, x, hx, rfl⟩
    · rintro ⟨r, ⟨hr, hin⟩, x, hx, rfl⟩
      exact ⟨r, hr, hin, x, hx, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [← Finset.sum_attach (g.rules.filter (fun r => r.input = A))
      (fun r => (CC g r.output k).ncard)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_image_of_injective, Set.ncard_eq_toFinset_card _ (hF r.1 r.2)]
    intro x y e
    simpa [Prod.ext_iff] using e
  · intro r _ r' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨x, _, rfl⟩ := hz
    obtain ⟨x', _, e⟩ := hz'
    simp only [Prod.mk.injEq] at e
    exact hne (Subtype.ext (List.cons.inj e.1).1.symm)

end TuriMath.ChomskySchutzenbergerEnumeration.D
