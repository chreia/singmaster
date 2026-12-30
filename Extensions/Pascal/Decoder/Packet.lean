module

public import Pascal.Decoder.Square
public import Pascal.Packet.Decode

/-!
# The packet decoder matrix

A row is now a linear map on the ordinary and packet inputs. Its entries
use no center parameter. All centers at once use the same matrix at
each choice of output masks.
-/

@[expose] public section

namespace Singmaster.Decoder

open Graph (W)
open Packet (Upper Ambient Small decode project packet)

variable {K ι E : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {p J d A N : ℕ} [Fact p.Prime] [CharP K p]

abbrev Output (ι : Type) (p A : ℕ) := Channel ι → Small p A
abbrev Input (ι : Type) (p N : ℕ) := Channel ι → Ambient p N

abbrev MatrixRow (ι E K : Type) (p A N : ℕ) :=
  E → Output ι p A → E → Input ι p N → K

/-- Coefficients of the decoder at a fixed family of output masks. -/
noncomputable def matrix (A N : ℕ) (G : E → E → Pool ι K)
    (ν : Channel ι → Upper p K) : MatrixRow ι E K p A N :=
  fun r u s i => decode ν u (fun j => Pi.single (i j) 1) (inChannels (G r s))

/-- Apply to the tensor product of an ordinary column and a family of packet
vectors. -/
noncomputable def read (M : MatrixRow ι E K p A N) (r : E) (u : Output ι p A)
    (w : E → K) (v : Channel ι → Ambient p N → K) : K :=
  ∑ s, ∑ i, M r u s i * w s * ∏ j, v j (i j)

theorem read_matrix (G : E → E → Pool ι K) (ν : Channel ι → Upper p K)
    (r : E) (u : Output ι p A) (w : E → K) (v : Channel ι → Ambient p N → K) :
    read (matrix A N G ν) r u w v = applyRow (decode ν u v) (G r) w := by
  rw [read, applyRow]
  apply Finset.sum_congr rfl
  intro s _
  rw [Packet.decode_matrix, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_right_comm _ _ _

/-- Every vector family in the translated packets except on the designated
channels tests only the retained central coefficients. -/
theorem packet_kills {a : Fin 4 → W p K} {bad : Finset (Channel ι)}
    (ν : Channel ι → Upper p K) (u : Output ι p A) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (a i.2) * ν i)) :
    Kills A d a bad (decode ν u v) := by
  intro f hf
  exact Packet.decode_zero ν u v (repeatedPoint ι a) hd hf.degree hf.order
    (fun i hi => hv i (failedBlocks_good hi))

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
variable {k m n e : ℕ} {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {a : Lift p m n g}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Pool ι K}
variable {bad : Finset (Channel ι)}

theorem matrix_helper (h : ∀ i, Decodes k J m n e d a i (V i))
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → K)
    {X' Y' : Type} {z : Products.Grid X' Y' K} (b : Lift p m n z)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (ν : Channel ι → Upper p K) (u : Output ι p A) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (b.point j.1 i.2) * ν i))
    (r : RowIndex r₁ r₂) :
    read (matrix A N (post W V) ν) r u (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) v = 0 := by
  rw [read_matrix]
  exact post_helper h W b j hk hA (packet_kills ν u v hd hv) r

theorem matrix_target (h : ∀ i, Decodes k J m n e d a i (V i))
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → K)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (ν : Channel ι → Upper p K) (u : Output ι p A) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (a.point j.1 i.2) * ν i))
    (r : RowIndex r₁ r₂) :
    read (matrix A N (post W V) ν) r u (g.S₁ J r₁ r₂ j) v =
      W j r * ∏ i, project ((Nat.le_add_right _ _).trans hd) (v i) (u i) ∧
    read (matrix A N (post W V) ν) r u (g.S₂ m e J r₁ r₂ j) v =
      W j r * ∏ i, project ((Nat.le_add_right _ _).trans hd) (v i) (u i) := by
  rw [read_matrix, read_matrix, ← Packet.decode_one ν u v ((Nat.le_add_right _ _).trans hd)]
  exact post_target h W j hk hA (packet_kills ν u v hd hv) r

end Singmaster.Decoder
