module

public import Pascal.Transport.Pass

/-!
# Endpoint orders and the common prefix

A single index contains the buffer, all auxiliary repetitions, and
the index read at an endpoint. Reading the first coordinate in the
specified equivalence exhibits the equal multiplicities explicitly.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Hermite

variable {D L q o n c p A W m : ℕ}

def centralList (m : ℕ) (y : ℤ) (x : Symbol m) := central y * x.val

namespace Pass

variable (P : Pass D L q o n)

abbrev Multiplicity (m : ℕ) := P.buffer × Fin (D/m^4)

def readerOrder (h : m^4 ∣ D) : P.Index ≃ Symbol m × P.Multiplicity m where
  toFun i := ((boxOrder h i.2).1, i.1, (boxOrder h i.2).2)
  invFun i := (i.2.1, (boxOrder h).symm (i.1,i.2.2))
  left_inv i := by simp
  right_inv i := by simp

def read (h : m^4 ∣ D) (i : P.Index) : Symbol m := (P.readerOrder h i).1

theorem read_val (h : m^4 ∣ D) (i : P.Index) :
    (P.read h i).val = canonical D m i.2 := by simp [read,readerOrder,canonical,h]

theorem start_eq (h : P.outer.first^4 ∣ D) :
    P.start = Subtype.val ∘ P.read h := by
  funext i
  exact (P.read_val h i).symm

theorem finish_eq (h : P.outer.first^4 ∣ D) (y : ℤ) :
    P.finish y = centralList P.outer.first y ∘ P.read h := by
  funext i
  exact congrArg (central y * ·) (P.read_val h i).symm

def common (R : Route D L q c) : Layer P.Index P.Index R.denom :=
  Layer.copies P.buffer R.main

variable [Fact p.Prime]

theorem estimate_prefix (R : Route D L q c) (h : R.first^4 ∣ D) (he : R.last = P.outer.first)
    (hu : ∀ i, PacketScale L q A W p (R.aperture i))
    {b : Fin c → ℕ} (hb : ∀ i, 2+nodes L (R.aperture i)+R.radius i.succ ≤ 2^(b i)) :
    Estimate (packetMap p L q A) (Subtype.val ∘ P.read h) P.start (P.common R)
      (R.bits b) (R.rate W) := by
  have hs := (R.translated hu hb 1).copies P.buffer
  simp only [one_mul, he] at hs
  rw [show Subtype.val ∘ P.read h = fun i => canonical D R.first i.2 by
    funext i; exact P.read_val h i]
  exact hs

end Pass
end Singmaster.Transport
