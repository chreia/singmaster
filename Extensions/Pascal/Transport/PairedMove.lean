module

public import Pascal.Transport.Reduced
public import Pascal.Transport.Expansion

/-!
# A move with two repaired permutations

The reference list is translated by a fixed group element. Only the
replacements are used to construct the auxiliary matrices.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {q J ν m d j r M e a s H E P D : ℕ} {L : Line J ν d} {T : Line j r e}

def translated (J ν m : ℕ) (c u : Mask) (i : Alphabet J ν m) : Mask :=
  c * repeatedList J ν m u i

def grounds (m : ℕ) (c u : Mask) (i : Symbol m) : Mask := c * (i.val * u)

theorem mismatch_samples (c : Mask) {u : Mask} (hu : Bounded s u)
    (J ν m : ℕ) (b : Bool) (t : ℤ) :
    mismatch (matchNodes J ν m u b) (samples J ν (grounds m c u) b t)
      (translated J ν m c (u * axis b t)) ≤ J*ν * edgeLoss m J (s*J) := by
  have h := mismatch_nodes hu J ν m b t
  rw [← mismatch_mul_left _ _ _ c] at h
  unfold samples translated
  simpa only [samples, grounds, offsetList, lineList, translated, mul_assoc] using! h

def pairedMove (L : Line J ν d) (T : Line j r e) (q M m : ℕ)
    (c u : Mask) (b : Bool) (t : ℤ) (A' B' : Alphabet J ν m → Mask) :
    Layer (Alphabet j r M × Alphabet J ν m) (Alphabet j r M × Alphabet J ν m)
      (e^6*d*e^6) :=
  let X := reducedSamples q J ν (grounds m c u) b 0
  let Y := reducedSamples q J ν (grounds m c u) b t
  let σ := matchNodes J ν m u b
  let W := Layer.copies (Alphabet j r M) (Layer.repeated (Symbol m) (L (t % (q^2 : ℕ))))
  ((repairEdge T M q σ.symm A' X).follow W).follow (repairEdge T M q σ Y B')

def pairedMoveError (J ν m s j r M q a k E D : ℕ) :=
  Fintype.card (Alphabet j r M) * moveError J ν m s k E +
    2 * (Fintype.card (Alphabet J ν m) * repairError j r M q a k D)

private theorem paired_sum {x y n k l C R : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    R + C*x*k + C*l + (R + C*y*k) ≤ C*(2*(n*k)+l) + 2*R := by
  calc
    _ ≤ R + C*n*k + C*l + (R + C*n*k) := by gcongr
    _ = _ := by ring

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  {F : Mask → U →ₗ[K] V}

structure Assistance (F : Mask → U →ₗ[K] V) (q a : ℕ)
    (L : Line J ν d) (T : Line j r e) (H E P D : ℕ) : Prop where
  pos : 0 < q
  fits : 2*q^2 + J ≤ a
  reduces : Reduces q L
  samples : LineCost F L (q^2) H E
  neutral : Neutral q T
  repairs : LineCost F T (Word.repairRadius q a) P D

variable [Module.Finite K U]

theorem simulate_movement (hc : Assistance F q a L T H E P D) (M : ℕ)
    (c : Mask) {u : Mask} (hu : Bounded s u) (b : Bool) (t : ℤ)
    {A' B' : Alphabet J ν m → Mask}
    (hA : Replacement q a A' (translated J ν m c u))
    (hB : Replacement q a B' (translated J ν m c (u * axis b t))) :
    Simulates F q j r M A' B' (movement L m u b t)
      (pairedMove L T q M m c u b t A' B') (P^6*H*P^6)
      (pairedMoveError J ν m s j r M q a (finrank K U) E D) := by
  have hx := replacement_samples hc.pos hc.fits ν (grounds m c u) b 0
  have hy := replacement_samples hc.pos hc.fits ν (grounds m c u) b t
  have h₁ := Simulates.perm hc.neutral hc.repairs M (matchNodes J ν m u b).symm
    hA.small hx.small hA.congruent hx.congruent
  have h₂ := simulate_samples hc.reduces hc.samples hc.pos j r M (grounds m c u) b t
  have h₃ := Simulates.perm hc.neutral hc.repairs M (matchNodes J ν m u b)
    hy.small hB.small hy.congruent hB.congruent
  apply (((h₁.follow h₂).follow h₃).castDen (show 1*d*1=d by simp) rfl).mono le_rfl
  rw [mismatch_symm, card_symbol]
  have hi := mismatch_samples c hu J ν m b 0
  rw [axis_zero, mul_one] at hi
  exact paired_sum hi (mismatch_samples c hu J ν m b t)

end Singmaster.Transport
