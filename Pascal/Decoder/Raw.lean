module

public import Pascal.Decoder.Coordinate
public import Pascal.Packet.Tensor

/-!
# The source and ideal as integral arrays with packet factors

The source uses a copy of the input mask and the initial packet section.
The ideal has the same integral transport and a small packet identity.
The operator on the source and the packet error uses the output mask.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Decoder

open Transport (Mask)
open Packet (packetBank tensorNum restricted)
open Cuts (rectangle)

variable {K ι Λ I O R S : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p A N : ℕ} [Fact p.Prime] [CharP K p]

variable (input : I → R) (output : O → S) (source : R → Mask)
variable (target : Λ → Channel ι → S → Mask)
variable (Z : Λ → Channel ι → Matrix O I ℤ) (c : Λ → Channel ι → K)
variable (l : Λ) (x : Channel ι → I) (i : Output ι p A) (y : Channel ι → O)

local notation "T" => packetBank p N A K input output source target Z c

def inputSection (p N A : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]
    (ν : Channel ι → Mask) (v : Input ι p N) (i : Output ι p A) : K :=
  ∏ j, (restricted p N A K (ν j) (Pi.single (i j) 1)) (v j)

omit [DecidableEq ι] in
theorem source_entry (v : Input ι p N) :
    (T).source l x i y v =
      (∏ j, c l j) * (tensorNum (Z l) y x : K) * inputSection p N A K (source ∘ input ∘ x) v i := by
  simp only [Cuts.Bank.source, packetBank, Finset.prod_mul_distrib,
    tensorNum, Matrix.of_apply, Int.cast_prod, inputSection, Function.comp_apply]

theorem ideal_entry (u : Output ι p A) :
    idealPacket (T) l x i y u =
      (∏ j, c l j) * (tensorNum (Z l) y x : K) * if u = i then 1 else 0 := by
  simp only [idealPacket, packetBank, Finset.prod_mul_distrib,
    tensorNum, Matrix.of_apply, Int.cast_prod, Pi.single_apply]

variable {J : ℕ} {L E : Type}
variable (z : Λ → Fin 4 → ℤ) (F : L → Rectangle.Poly ℤ) (W : E → Rectangle.Poly ℤ)
variable (u : Products.Jet J) (a b r : L)

omit [DecidableEq ι] in
theorem actual_source (v : Input ι p N) (s : E) :
    rectangle (Rectangle.actual K z F W J) (T).source ((x,a),(i,b)) (l,u,y) (r,v,s) =
      ((Rectangle.integral z F W J l u a b r s * tensorNum (Z l) y x : ℤ) : K) *
        (∏ j, c l j) * inputSection p N A K (source ∘ input ∘ x) v i := by
  change Rectangle.actual K z F W J l u a b r s * (T).source l x i y v = _
  rw [source_entry, Int.cast_mul, Rectangle.actual]
  ac_rfl

theorem actual_ideal (j : Output ι p A) (t : Λ × Products.Jet J) [DecidableEq Λ] :
    rectangle (Rectangle.ideal K z F J) (idealPacket (T)) ((x,a),(i,b)) (l,u,y) (r,j,t) =
      ((Rectangle.integralIdeal z F J l u a b r t * tensorNum (Z l) y x : ℤ) : K) *
        (∏ j, c l j) * if j = i then 1 else 0 := by
  change Rectangle.ideal K z F J l u a b r t * idealPacket (T) l x i y j = _
  rw [ideal_entry, Int.cast_mul, Rectangle.ideal]
  ac_rfl

variable {U : Type}

theorem actual_decoded [Fintype E] [DecidableEq E] (D : Operator ι K E U p A N)
    (out : O → Mask) (j : Output ι p A) (t : U) :
    operate D out (rectangle (Rectangle.actual K z F W J) (T).source)
        ((x,a),(i,b)) (l,u,y) (r,j,t) =
      ∑ w : Input ι p N × E,
        D.entries (out ∘ y) (j,t) w *
          (((Rectangle.integral z F W J l u a b r w.2 * tensorNum (Z l) y x : ℤ) : K) *
            (∏ j, c l j) * inputSection p N A K (source ∘ input ∘ x) w.1 i) := by
  rw [operate_entries]
  exact Finset.sum_congr rfl fun w _ => congrArg (_ * ·)
    (actual_source input output source target Z c l x i y z F W u a b r w.1 w.2)

end Singmaster.Decoder
