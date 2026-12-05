import Mathlib

namespace TuriMath.ChomskySchutzenbergerEnumeration.Alg

open MvPolynomial

theorem taylor {K B ι : Type*} [CommRing K] [CommRing B] [Algebra K B] [Fintype ι]
    [DecidableEq ι] (I : Ideal B) (hI : I ^ 2 = ⊥) (b d : ι → B) (hd : ∀ j, d j ∈ I)
    (p : MvPolynomial ι K) :
    aeval (b + d) p = aeval b p + ∑ j, aeval b (pderiv j p) * d j := by
  have hdd : ∀ i j, d i * d j = 0 := by
    intro i j
    have : d i * d j ∈ I ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul (hd i) (hd j)
    rw [hI] at this; simpa using this
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]; ring
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, ih, pderiv_mul, pderiv_X, Pi.add_apply]
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    have h1 : ∑ j, aeval b (pderiv j p) * d j * d n = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [mul_assoc, hdd, mul_zero]
    have h2 : ∑ x, aeval b (p * Pi.single (M := fun _ : ι => MvPolynomial ι K) x 1 n) * d x = aeval b p * d n := by
      have : ∀ x, aeval b (p * Pi.single (M := fun _ : ι => MvPolynomial ι K) x 1 n) * d x
          = if x = n then aeval b p * d n else 0 := by
        intro x
        by_cases h : x = n
        · subst h; simp
        · simp [Pi.single_apply, Ne.symm h, h]
      rw [Finset.sum_congr rfl (fun x _ => this x)]; simp
    have h3 : ∑ x, aeval b ((pderiv x) p * X n) * d x
        = ∑ i, (aeval b) ((pderiv i) p) * d i * b n := by
      apply Finset.sum_congr rfl; intro x _; simp; ring
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [h1, h2, h3]; ring

theorem algebraic_of_jacobian {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial ι K) (S : ι → L)
    (hS : ∀ i, S i = MvPolynomial.aeval S (P i))
    (hdet : (Matrix.of fun i j => (if i = j then (1:L) else 0) -
      MvPolynomial.aeval S (MvPolynomial.pderiv j (P i))).det ≠ 0) :
    ∀ i, IsAlgebraic K (S i) := by
  set Δ : L := (Matrix.of fun i j => (if i = j then (1:L) else 0) -
      MvPolynomial.aeval S (MvPolynomial.pderiv j (P i))).det with hΔ
  let E : Subalgebra K L := Algebra.adjoin K (Set.range S ∪ {Δ⁻¹})
  have hSE : ∀ i, S i ∈ E := fun i =>
    Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hΔE : Δ⁻¹ ∈ E := Algebra.subset_adjoin (Or.inr rfl)
  let s : ι → E := fun i => ⟨S i, hSE i⟩
  have hsval : ∀ p : MvPolynomial ι K, (aeval s p).1 = aeval S p := by
    intro p
    have := MvPolynomial.comp_aeval_apply (f := s) E.val p
    exact this
  have hs : ∀ i, s i = aeval s (P i) := fun i => Subtype.ext (by rw [hsval]; exact hS i)
  let ME : Matrix ι ι E := Matrix.of fun i j => (if i = j then (1:E) else 0) -
      aeval s (pderiv j (P i))
  have hME : ME.map E.val = Matrix.of fun i j => (if i = j then (1:L) else 0) -
      MvPolynomial.aeval S (MvPolynomial.pderiv j (P i)) := by
    ext i j
    simp only [Matrix.map_apply, ME, Matrix.of_apply, map_sub, ← hsval]
    by_cases h : i = j <;> simp [h]
  have hdetE : E.val ME.det = Δ := by
    rw [hΔ, ← hME]; simpa using (RingHom.map_det E.val.toRingHom ME)
  have hunit : ME.det * ⟨Δ⁻¹, hΔE⟩ = 1 := by
    apply Subtype.ext
    have : (ME.det).1 = Δ := hdetE
    simp [this, mul_inv_cancel₀ hdet]
  have hFU : Algebra.FormallyUnramified K E := by
    rw [Algebra.FormallyUnramified.iff_comp_injective]
    intro B _ _ I hI φ ψ hφψ
    -- difference
    have hdI : ∀ i, φ (s i) - ψ (s i) ∈ I := by
      intro i
      rw [← Ideal.Quotient.eq]
      exact congrArg (fun f : E →ₐ[K] B ⧸ I => f (s i)) hφψ
    set d : ι → B := fun i => φ (s i) - ψ (s i) with hd
    have hφs : ∀ q : MvPolynomial ι K, φ (aeval s q) = aeval (fun i => φ (s i)) q := by
      intro q
      exact MvPolynomial.comp_aeval_apply (f := s) φ q
    have hψs : ∀ q : MvPolynomial ι K, ψ (aeval s q) = aeval (fun i => ψ (s i)) q := by
      intro q
      exact MvPolynomial.comp_aeval_apply (f := s) ψ q
    have hsplit : (fun i => φ (s i)) = (fun i => ψ (s i)) + d := by
      funext i; simp [hd]
    have key : ∀ i, d i = ∑ j, aeval (fun i => ψ (s i)) (pderiv j (P i)) * d j := by
      intro i
      have h1 : φ (s i) = ψ (s i) + ∑ j, aeval (fun i => ψ (s i)) (pderiv j (P i)) * d j := by
        conv_lhs => rw [hs i, hφs, hsplit]
        rw [taylor I hI _ d hdI, ← hψs, ← hs i]
      simp only [hd]; rw [sub_eq_iff_eq_add', h1]
    set Mψ : Matrix ι ι B := ME.map ψ with hMψ
    have hMd : Mψ.mulVec d = 0 := by
      funext i
      simp only [hMψ, Matrix.mulVec, dotProduct, Matrix.map_apply, ME, Matrix.of_apply, map_sub,
        sub_mul, Finset.sum_sub_distrib, hψs, Pi.zero_apply]
      rw [← key i]
      simp [ite_mul]
    have hdetU : IsUnit Mψ.det := by
      have : Mψ.det = ψ ME.det := by rw [hMψ]; simpa using (RingHom.map_det ψ.toRingHom ME).symm
      rw [this]
      exact (IsUnit.of_mul_eq_one _ hunit).map ψ
    have hd0 : d = 0 := by
      have := congrArg (Matrix.mulVec (Mψ.adjugate)) hMd
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at this
      funext i
      have h := congrFun this i
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h
      exact (hdetU.mul_right_eq_zero).1 h
    have hsame : ∀ i, φ (s i) = ψ (s i) := fun i => sub_eq_zero.1 (congrFun hd0 i)
    have hdet_same : φ ME.det = ψ ME.det := by
      have hm : ∀ f : E →ₐ[K] B, f ME.det = (ME.map f).det := fun f => by
        simpa using RingHom.map_det f.toRingHom ME
      rw [hm φ, hm ψ]
      congr 1
      ext i j
      simp only [Matrix.map_apply, ME, Matrix.of_apply, map_sub, hφs, hψs]
      have : (fun i => φ (s i)) = fun i => ψ (s i) := funext hsame
      rw [this]
      by_cases h : i = j <;> simp [h]
    have hu : φ ⟨Δ⁻¹, hΔE⟩ = ψ ⟨Δ⁻¹, hΔE⟩ := by
      have e1 : φ ME.det * φ ⟨Δ⁻¹, hΔE⟩ = 1 := by rw [← map_mul, hunit, map_one]
      have e2 : ψ ME.det * ψ ⟨Δ⁻¹, hΔE⟩ = 1 := by rw [← map_mul, hunit, map_one]
      rw [hdet_same] at e1
      calc φ ⟨Δ⁻¹, hΔE⟩ = (ψ ME.det * ψ ⟨Δ⁻¹, hΔE⟩) * φ ⟨Δ⁻¹, hΔE⟩ := by rw [e2, one_mul]
        _ = ψ ⟨Δ⁻¹, hΔE⟩ * (ψ ME.det * φ ⟨Δ⁻¹, hΔE⟩) := by ring
        _ = ψ ⟨Δ⁻¹, hΔE⟩ := by rw [e1, mul_one]
    ext ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | hx
      · exact hsame i
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact hu
    | algebraMap r =>
      exact (φ.commutes r).trans (ψ.commutes r).symm
    | add x y hx hy hxm hym =>
      change φ (⟨x, hx⟩ + ⟨y, hy⟩) = ψ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, hxm, hym]
    | mul x y hx hy hxm hym =>
      change φ (⟨x, hx⟩ * ⟨y, hy⟩) = ψ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, map_mul, hxm, hym]
  have := Algebra.FormallyUnramified.finite_of_free K E
  intro i
  exact ((Algebra.IsIntegral.isIntegral (R := K) (s i)).map E.val).isAlgebraic

theorem algebraic_of_system {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial ι (Polynomial ℚ)) (S : ι → PowerSeries ℚ)
    (hS : ∀ i, S i = MvPolynomial.aeval S (P i))
    (hdet : PowerSeries.constantCoeff
      (Matrix.of fun i j => (if i = j then (1:PowerSeries ℚ) else 0) -
        MvPolynomial.aeval S (MvPolynomial.pderiv j (P i))).det ≠ 0) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (S i) := by
  classical
  let R := Polynomial ℚ
  let B := PowerSeries ℚ
  let K := FractionRing R
  let L := FractionRing B
  have hinjRB : Function.Injective (algebraMap R B) := Polynomial.coe_injective ℚ
  have hinjBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq R B L]
    exact hinjBL.comp hinjRB
  letI : Algebra K L := FractionRing.liftAlgebra R L
  have hKL : IsScalarTower R K L := inferInstance
  let f : B →ₐ[R] L := IsScalarTower.toAlgHom R B L
  let P' : ι → MvPolynomial ι K := fun i => MvPolynomial.map (algebraMap R K) (P i)
  let S' : ι → L := fun i => algebraMap B L (S i)
  have hcomp : ∀ q : MvPolynomial ι R, MvPolynomial.aeval S' (MvPolynomial.map (algebraMap R K) q)
      = algebraMap B L (MvPolynomial.aeval S q) := by
    intro q
    rw [MvPolynomial.aeval_map_algebraMap]
    exact (MvPolynomial.comp_aeval_apply (f := S) f q).symm
  have hS' : ∀ i, S' i = MvPolynomial.aeval S' (P' i) := by
    intro i
    simp only [S', P']
    rw [hcomp, ← hS i]
  have hdet' : (Matrix.of fun i j => (if i = j then (1:L) else 0) -
      MvPolynomial.aeval S' (MvPolynomial.pderiv j (P' i))).det ≠ 0 := by
    have hmat : (Matrix.of fun i j => (if i = j then (1:L) else 0) -
        MvPolynomial.aeval S' (MvPolynomial.pderiv j (P' i)))
        = (Matrix.of fun i j => (if i = j then (1:B) else 0) -
        MvPolynomial.aeval S (MvPolynomial.pderiv j (P i))).map (algebraMap B L) := by
      ext i j
      simp only [P', Matrix.of_apply, Matrix.map_apply, map_sub]
      rw [MvPolynomial.pderiv_map, hcomp]
      split_ifs <;> simp only [map_one, map_zero]
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    apply hdet
    have h0 := hinjBL (h.trans (map_zero _).symm)
    rw [h0, map_zero]
  have hmain := algebraic_of_jacobian P' S' hS' hdet'
  intro i
  have h1 : IsAlgebraic K (S' i) := hmain i
  have h2 : IsAlgebraic R (S' i) := (IsFractionRing.isAlgebraic_iff R K L).2 h1
  exact (isAlgebraic_algebraMap_iff (A := L) hinjBL).1 h2

end TuriMath.ChomskySchutzenbergerEnumeration.Alg
