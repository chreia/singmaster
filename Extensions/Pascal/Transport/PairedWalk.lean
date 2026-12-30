module

public import Pascal.Transport.PairedMove

/-!
# Simulating a word on a buffered alphabet
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {q J ν m d j r M e a s H E P D ℓ W : ℕ} {L : Line J ν d} {T : Line j r e}

def pairedWalk (L : Line J ν d) (T : Line j r e) (q M m : ℕ) (c u : Mask) :
    (w : Word) → (Alphabet J ν m → Mask) → (Alphabet J ν m → Mask) →
    Layer (Alphabet j r M × Alphabet J ν m) (Alphabet j r M × Alphabet J ν m)
      ((e^6*d*e^6)^w.length * e^6)
  | [], A', B' =>
      (repairEdge T M q (Equiv.refl _) A' B').castDen (by simp)
  | z :: w, A', B' =>
      let v := u * axis z.1 z.2
      let I := fun i => reduce (q^2) (translated J ν m c v i)
      ((pairedMove L T q M m c u z.1 z.2 A' I).follow
        (pairedWalk L T q M m c v w I B')).castDen (by
          rw [List.length_cons, pow_succ' (e^6*d*e^6), Nat.mul_assoc (e^6*d*e^6)])

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V}

theorem simulate_walk (hc : Assistance F q a L T H E P D)
    (M : ℕ) (c : Mask) {u : Mask} {v : ℕ} {w : Word} (hu : Bounded v u)
    (hw : Word.Controlled ℓ W w) (hs : v+w.length*W ≤ s)
    {A' B' : Alphabet J ν m → Mask}
    (hA : Replacement q a A' (translated J ν m c u))
    (hB : Replacement q a B' (translated J ν m c (u * Word.run w))) :
    Simulates F q j r M A' B' (walk L m u w)
      (pairedWalk L T q M m c u w A' B') ((P^6*H*P^6)^w.length * P^6)
      (w.length * pairedMoveError J ν m s j r M q a (finrank K U) E D +
        Fintype.card (Alphabet J ν m) * repairError j r M q a (finrank K U) D) := by
  induction w generalizing v u A' with
  | nil =>
    rw [Word.run_nil, mul_one] at hB
    have h := Simulates.perm hc.neutral hc.repairs M (Equiv.refl _)
      hA.small hB.small hA.congruent hB.congruent
    rw [pairedWalk, walk]
    apply (h.castDen rfl _).mono
    · simp
    · simp [mismatch]
  | cons z w ih =>
    obtain ⟨hz, hw⟩ := Word.controlled_cons.mp hw
    rw [List.length_cons, Nat.succ_mul] at hs
    rw [Word.run_cons, ← mul_assoc] at hB
    have hI := Replacement.canonical hc.pos (show q^2 ≤ a by have := hc.fits; omega)
      (translated J ν m c (u * axis z.1 z.2))
    have h₁ := simulate_movement hc M c (hu.mono (show v ≤ s by omega)) z.1 z.2 hA hI
    have h₂ := ih (hu.mul (bounded_axis z.1 hz.1)) hw (by omega) hI hB
    rw [pairedWalk, walk]
    apply ((h₁.follow h₂).castDen _ _).mono
    · rw [List.length_cons, pow_succ' (P^6*H*P^6), Nat.mul_assoc (P^6*H*P^6)]
    · rw [List.length_cons, Nat.succ_mul]
      omega

end Singmaster.Transport
