module

public import Pascal.Transport.PairedWalk

/-!
# A buffered helper for one enlargement

There are two repair layers for each of the ten moves, one final
repair of the walk endpoint, and one for the product matching.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {q J ν m d j r M e a H E P D W : ℕ} {L : Line J ν d} {T : Line j r e}

def reducedProduct (q : ℕ) (c : Mask) (i : ExpansionIndex J ν m M) : Mask :=
  reduce (q^2) (c * product i)

def pairedEnlarge (L : Line J ν d) (T : Line j r e) (q W m M : ℕ)
    (c : Mask) (A' : ExpansionIndex J ν m M → Mask) (g : Symbol M) :
    Layer (Alphabet j r W × Alphabet J ν m) (Alphabet j r W × Alphabet J ν m)
      ((e^6*d*e^6)^10 * e^6) :=
  pairedWalk L T q W m c 1 (Word.expansion M g.val) (fun i => A' (i,g))
    (fun i => reducedProduct q c (i,g))

def pairedSize (d e : ℕ) := (e^6*d*e^6)^10 * e^6 * e^6

theorem pairedSize_eq (d e : ℕ) : pairedSize d e = d^10 * e^132 := by
  unfold pairedSize
  ring

theorem paired_pos (hd : 0 < d) (he : 0 < e) : 0 < (e^6*d*e^6)^10 * e^6 := by
  positivity

def pairedExpansion (L : Line J ν d) (T : Line j r e) (q W m M : ℕ)
    (c : Mask) (A' B' : ExpansionIndex J ν m M → Mask) :
    Layer (Alphabet j r W × ExpansionIndex J ν m M) (Alphabet j r W × ExpansionIndex J ν m M)
      (pairedSize d e) :=
  (Layer.bundled (paired_pos (L 0).positive (T 0).positive)
    (pairedEnlarge L T q W m M c A')).follow
      (repairEdge T W q (productPerm J ν m M) (reducedProduct q c) B')

def pairedExpandError (J ν m M j r W q a k E D : ℕ) :=
  Fintype.card (Alphabet j r W) * expandError J ν m M k E +
    22 * (Fintype.card (ExpansionIndex J ν m M) * repairError j r W q a k D)

private theorem paired_join {x t C R n y k z : ℕ} (hx : x ≤ n*y) :
    z * (10*(C*t+2*(n*R)) + n*R) + (n*z*R + C*x*k) ≤
      C * (z*(10*t)+n*y*k) + 22*(n*z*R) := by
  calc
    _ ≤ z * (10*(C*t+2*(n*R)) + n*R) + (n*z*R + C*(n*y)*k) := by gcongr
    _ = _ := by ring

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V} {A' B' : ExpansionIndex J ν m M → Mask}

theorem simulate_enlarge (hc : Assistance F q a L T H E P D) (W : ℕ) (c : Mask)
    (hA : Replacement q a A' (fun i => c * initial i)) (g : Symbol M) :
    Simulates F q j r W (fun i => A' (i,g)) (fun i => reducedProduct q c (i,g))
      (expandLayer L m g) (pairedEnlarge L T q W m M c A' g)
      ((P^6*H*P^6)^10 * P^6)
      (10 * pairedMoveError J ν m (10*M) j r W q a (finrank K U) E D +
        Fintype.card (Alphabet J ν m) * repairError j r W q a (finrank K U) D) := by
  apply simulate_walk hc W c (bounded_one 0) (Word.expansion_controlled g.property)
    (show 0+(Word.expansion M g.val).length*M ≤ 10*M by simp)
  · rw [show translated J ν m c 1 = fun i => c * initial (i,g) by
      funext i; simp [translated, initial, repeatedList]]
    exact hA.relabel (fun i => (i,g))
  · rw [Word.run_expansion, one_mul]
    exact Replacement.canonical hc.pos (by have := hc.fits; omega)
      (translated J ν m c g.val)

theorem simulate_expansion (hc : Assistance F q a L T H E P D) (W : ℕ)
    (hm : m ≤ M) (c : Mask)
    (hA : Replacement q a A' (fun i => c * initial i))
    (hB : Replacement q a B' (fun i => c * terminal i)) :
    Simulates F q j r W A' B' (expansion L m M)
      (pairedExpansion L T q W m M c A' B') (pairedSize H P)
      (pairedExpandError J ν m M j r W q a (finrank K U) E D) := by
  have hd : d ≤ H := (hc.samples 1 false 0 (by simp)).height.1
  have he : e ≤ P := (hc.repairs 1 false 0 (by simp)).height.1
  have hs : (e^6*d*e^6)^10 * e^6 ≤ (P^6*H*P^6)^10 * P^6 := by gcongr
  have hi : Replacement q a (reducedProduct q c)
      (fun i : ExpansionIndex J ν m M => c * product i) :=
    Replacement.canonical hc.pos (by have := hc.fits; omega) _
  have hh := Simulates.blocks (q := q) (F := F)
    (A := A') (B := reducedProduct q c)
    (R := fun i : Symbol M => expandLayer L m i)
    (S := pairedEnlarge L T q W m M c A')
    (Nat.pow_pos (L 0).positive)
    (paired_pos (L 0).positive (T 0).positive) hs
    (fun g => simulate_enlarge hc W c hA g)
  have ht := Simulates.perm hc.neutral hc.repairs W (productPerm J ν m M)
    hi.small hB.small hi.congruent hB.congruent
  apply ((hh.follow ht).castDen (Nat.mul_one _) rfl).mono le_rfl
  have hp := mismatch_product J ν hm
  rw [card_alphabet] at hp
  unfold pairedMoveError pairedExpandError expandError
  rw [mismatch_mul_left, card_symbol, card_expansionIndex, card_alphabet J ν m]
  exact paired_join hp

end Singmaster.Transport
