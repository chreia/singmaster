module

public import Wide.Polarization.Transfer

/-!
# Transfer for linear operators on arrays
-/

@[expose] public section

namespace Singmaster.Polarization

/-- The integral coordinate vectors determine the matrix over every coefficient ring.
Transporting through currying lets the determinant test act on both indices at once. -/
theorem nested_injective_large_primes {I B : Type} [Fintype I] [Fintype B]
    (f : ∀ (K : Type) [CommRing K], (I → B → K) →ₗ[K] (I → B → K))
    (hf : ∀ (K : Type) [CommRing K] (u : I → B → ℤ) (i : I) (b : B),
      f K (fun j c => (u j c : K)) i b = (f ℤ u i b : K))
    (hinj : Function.Injective (f ℝ)) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → Function.Injective (f (ZMod p)) := by
  classical
  let flat (K : Type) [CommRing K] := (LinearEquiv.curry K K I B).symm.conj (f K)
  let A := LinearMap.toMatrix' (flat ℤ)
  have hmap (K : Type) [CommRing K] :
      A.map (Int.castRingHom K) = LinearMap.toMatrix' (flat K) := by
    ext ⟨i, b⟩ j
    change (f ℤ (fun k c => (Pi.single j (1 : ℤ) : I × B → ℤ) (k, c)) i b : K) =
      f K (fun k c => (Pi.single j (1 : K) : I × B → K) (k, c)) i b
    rw [← hf K]
    have e : (fun k c => (((Pi.single j (1 : ℤ) : I × B → ℤ) (k, c) : ℤ) : K)) =
        (fun k c => (Pi.single j (1 : K) : I × B → K) (k, c)) := by
      funext k c
      simp [Pi.single_apply]
    rw [e]
  have hi (K : Type) [CommRing K] :
      Function.Injective (A.map (Int.castRingHom K)).mulVec ↔ Function.Injective (f K) := by
    rw [hmap K, show (LinearMap.toMatrix' (flat K)).mulVec = flat K from
      funext (LinearMap.toMatrix'_mulVec (flat K))]
    let e := (LinearEquiv.curry K K I B).symm
    change Function.Injective (e.conj (f K)) ↔ _
    constructor
    · intro h x y hxy
      apply e.injective
      apply h
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, hxy]
    · intro h x y hxy
      exact e.symm.injective (h (e.injective hxy))
  obtain ⟨P, hP⟩ := mulVec_injective_large_primes A ((hi ℝ).mpr hinj)
  exact ⟨P, fun p _ hp => (hi (ZMod p)).mp (hP p hp)⟩

end Singmaster.Polarization
