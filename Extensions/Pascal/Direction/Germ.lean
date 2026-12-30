module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Pascal.Direction.Descent

/-!
# A generic point from a sequence of integral points

An ultrafilter extending the tail filter picks a component of an algebraic
curve. Every polynomial equality at the resulting point holds on a set in
the ultrafilter. A rational projection preserves all the integral zeroes
of an equation of minimal degree.
-/

@[expose] public section

namespace Singmaster.Directions

open Filter MvPolynomial

variable {k : Type} [Field k]

/-- Evaluation commutes with change of coefficients and points. -/
theorem map_eval_pair {L : Type} [Field L] (f : k →+* L)
    (a b : k) (P : MvPolynomial (Fin 2) k) :
    f (eval ![a,b] P) = eval ![f a,f b] (P.map f) := by
  rw [eval_map, eval₂_comp]
  have h : f ∘ ![a,b] = ![f a,f b] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

variable (U : Ultrafilter ℕ)

local notation "K" => Germ (U : Filter ℕ) k

/-- The coefficients act by constant sequences. -/
@[instance_reducible] noncomputable def germAlgebra (F : Type) [Field F] :
    Algebra F (Germ (U : Filter ℕ) F) :=
  ((Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ F)).toAlgebra

attribute [local instance] germAlgebra

theorem eval_germ (f g : ℕ → k) (P : MvPolynomial (Fin 2) k) :
    aeval ![(f : K), (g : K)] P = ((fun i => eval ![f i, g i] P) : K) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      rfl
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, eval_X, hp]
      fin_cases j <;> rfl

theorem zero_germ (f g : ℕ → k) (P : MvPolynomial (Fin 2) k) :
    aeval ![(f : K), (g : K)] P = 0 ↔
      ∀ᶠ i in (U : Filter ℕ), eval ![f i, g i] P = 0 := by
  rw [eval_germ]
  exact Germ.coe_eq (g := fun _ => (0 : k))

theorem germ_transcendental [CharZero k] [IsAlgClosed k]
    (hU : (U : Filter ℕ) ≤ atTop) {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) :
    Transcendental k ((fun i => (A i : k)) : K) := by
  let z : K := (fun i => (A i : k))
  intro hz
  have hI : IsIntegral k z := hz.isIntegral
  have h := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hI)
  have he : Polynomial.aeval z (minpoly k z) = 0 := minpoly.aeval k z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, (minpoly.monic hI).leadingCoeff,
    Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg, ← map_neg] at he
  have h' : ∀ᶠ i in (U : Filter ℕ), (A i : k) = -(minpoly k z).coeff 0 :=
    Germ.coe_eq.mp he
  obtain ⟨i,hi⟩ := h'.exists
  obtain ⟨j,hj,hlt⟩ := (h'.and ((hA.eventually (eventually_gt_atTop (A i))).filter_mono hU)).exists
  exact hlt.ne (Nat.cast_injective (hi.trans hj.symm))

theorem eval_nat_pair [Algebra ℚ k] (a b : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    eval ![(a : k),(b : k)] (P.map (algebraMap ℚ k)) = 0 ↔ eval ![(a : ℚ),(b : ℚ)] P = 0 := by
  have h := map_eval_pair (algebraMap ℚ k) (a : ℚ) (b : ℚ) P
  rw [map_natCast, map_natCast] at h
  rw [← h, map_eq_zero_iff _ (algebraMap ℚ k).injective]

theorem vanishing_irreducible {L : Type} [Field L] (f : MvPolynomial (Fin 2) k →+* L)
    (G : MvPolynomial (Fin 2) k) (hne : G ≠ 0) (hz : f G = 0)
    (hmin : ∀ P, P ≠ 0 → f P = 0 → G.totalDegree ≤ P.totalDegree) :
    Irreducible G := by
  have hu (P : MvPolynomial (Fin 2) k) (hp : P ≠ 0) (h : P.totalDegree = 0) : IsUnit P := by
    have hc := totalDegree_eq_zero_iff_eq_C.mp h
    have hco : P.coeff 0 ≠ 0 := by
      intro he
      exact hp (hc.trans (by rw [he, map_zero]))
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr hco).map C
  refine ⟨fun h => (h.map f).ne_zero hz, ?_⟩
  intro a b hab
  have hprod : a*b ≠ 0 := hab ▸ hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hprod
  have hd : G.totalDegree = a.totalDegree + b.totalDegree := by
    rw [hab, totalDegree_mul_of_isDomain ha hb]
  rw [hab, map_mul] at hz
  rcases mul_eq_zero.mp hz with h | h
  · have hle := hmin a ha h
    exact .inr (hu b hb (by omega))
  · have hle := hmin b hb h
    exact .inl (hu a ha (by omega))

/-- One rational equation cuts out the chosen component geometrically. -/
theorem germ_component [CharZero k] [Algebra ℚ k] (A B : ℕ → ℕ)
    {F : MvPolynomial (Fin 2) ℚ} (hne : F ≠ 0)
    (hF : ∀ i, eval ![(A i : ℚ),(B i : ℚ)] F = 0) :
    ∃ G : MvPolynomial (Fin 2) ℚ, Irreducible (G.map (algebraMap ℚ k)) ∧
      aeval ![((fun i => (A i : k)) : K), ((fun i => (B i : k)) : K)]
        (G.map (algebraMap ℚ k)) = 0 := by
  classical
  let f : MvPolynomial (Fin 2) k →+* K := (aeval
    ![((fun i => (A i : k)) : K), ((fun i => (B i : k)) : K)]).toRingHom
  have zero (P : MvPolynomial (Fin 2) k) :
      f P = 0 ↔ ∀ᶠ i in (U : Filter ℕ), eval ![(A i : k),(B i : k)] P = 0 :=
    zero_germ U (fun i => (A i : k)) (fun i => (B i : k)) P
  have nz (P : MvPolynomial (Fin 2) ℚ) (h : P ≠ 0) : P.map (algebraMap ℚ k) ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ k).injective)).mpr h
  have h : ∃ n, ∃ P, P ≠ 0 ∧ f P = 0 ∧ P.totalDegree = n := by
    exact ⟨_,_,nz F hne,(zero _).mpr (.of_forall fun i => (eval_nat_pair _ _ _).mpr (hF i)),rfl⟩
  obtain ⟨P,hP,hz,hd⟩ := Nat.find_spec h
  obtain ⟨G,hG,hD,hproj⟩ := project P hP
  have hv := (zero _).mpr (((zero P).mp hz).mono fun i hi => hproj _ _ hi)
  refine ⟨G, vanishing_irreducible f _ (nz G hG) hv ?_, hv⟩
  intro H hn hh
  exact hD.trans (hd.le.trans (Nat.find_min' h ⟨H,hn,hh,rfl⟩))

end Singmaster.Directions
