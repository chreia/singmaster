module

public import Pascal.Rectangle.Main
public import Pascal.Packet.Wire
public import Pascal.Products.TransportCosts

/-!
# The six integral indices of a letter

The middle index consists of the center, the total Taylor order and
the output transport index. Input and output masks are copied at the
first and last vertices. The integral arrays are independent of the field.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products

variable {Λ J σ I O R S L E : Type*} [Fintype σ]
  [DecidableEq R] [DecidableEq S]

abbrev Letter (σ I O R S Λ J L E : Type*) (K : Type*) :=
  (σ → R) → ((σ → I) × L) → L → Cuts.Middle Λ J (σ → O) → L → ((σ → S) × E) → K

def masked (input : I → R) (output : O → S)
    (F : Cuts.Features ℤ Λ J L L L E) (Z : Λ → σ → Matrix O I ℤ) :
    Letter σ I O R S Λ J L E ℤ :=
  fun α x b m r ν =>
    if α = input ∘ x.1 ∧ ν.1 = output ∘ m.2.2 then
      F m.1 m.2.1 x.2 b r ν.2 * Packet.wireNum Z m.1 m.2.2 x.1
    else 0

variable (input : I → R) (output : O → S)
  (F : Cuts.Features ℤ Λ J L L L E) (Z : Λ → σ → Matrix O I ℤ)

theorem masked_apply (l : Λ) (j : J) (x : σ → I) (y : σ → O) (a b r : L) (s : E) :
    masked input output F Z (input ∘ x) (x,a) b (l,j,y) r (output ∘ y,s) =
      F l j a b r s * Packet.tensorNum (Z l) y x := by
  simp only [masked, and_self, ite_true]
  rfl

theorem masked_cast (K : Type*) [CommRing K] (α : σ → R) (x : (σ → I) × L) (b : L)
    (m : Cuts.Middle Λ J (σ → O)) (r : L) (ν : (σ → S) × E) :
    (masked input output F Z α x b m r ν : K) =
      if α = input ∘ x.1 ∧ ν.1 = output ∘ m.2.2 then
        (F m.1 m.2.1 x.2 b r ν.2 : K) * (Packet.wireNum Z m.1 m.2.2 x.1 : K)
      else 0 := by
  unfold masked
  split <;> simp only [Int.cast_zero, Int.cast_mul]

def Bounded (F : Letter σ I O R S Λ J L E ℤ) (B : ℕ) : Prop :=
  ∀ α x b m r ν, (F α x b m r ν).natAbs ≤ B

def Modulo (q : ℕ) (F G : Letter σ I O R S Λ J L E ℤ) : Prop :=
  ∀ α x b m r ν, F α x b m r ν ≡ G α x b m r ν [ZMOD (q : ℤ)]

variable {F Z} {G : Cuts.Features ℤ Λ J L L L E} {W : Λ → σ → Matrix O I ℤ}
  {T A q : ℕ}

theorem masked_bound (hF : ∀ l j a b c d, (F l j a b c d).natAbs ≤ A)
    (hZ : ∀ l y x, (Packet.wireNum Z l y x).natAbs ≤ T) :
    Bounded (masked input output F Z) (T*A) := by
  intro α x b m r ν
  unfold masked
  split
  · rw [Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (hZ _ _ _) (hF _ _ _ _ _ _)
  · exact Nat.zero_le _

theorem masked_modEq (hF : ∀ l j a b c d, F l j a b c d ≡ G l j a b c d [ZMOD (q : ℤ)])
    (hZ : ∀ l y x, Packet.wireNum Z l y x ≡ Packet.wireNum W l y x [ZMOD (q : ℤ)]) :
    Modulo q (masked input output F Z) (masked input output G W) := by
  intro α x b m r ν
  unfold masked
  split
  · exact (hF _ _ _ _ _ _).mul (hZ _ _ _)
  · exact .rfl

theorem masked_ne {l : Λ} {j : J} {a b r : L} {s : E} {x : σ → I} {y : σ → O}
    (hf : F l j a b r s ≠ 0) (hz : Packet.wireNum Z l y x ≠ 0) :
    masked input output F Z ≠ 0 := by
  intro he
  have h := masked_apply input output F Z l j x y a b r s
  rw [he] at h
  exact mul_ne_zero hf hz h.symm


section Arithmetic
omit [Fintype σ] [DecidableEq R] [DecidableEq S]

variable {P Q : Letter σ I O R S Λ J L E ℤ}

theorem Bounded.mono (h : Bounded P A) (ha : A ≤ T) : Bounded P T :=
  fun _ _ _ _ _ _ => (h _ _ _ _ _ _).trans ha

theorem Bounded.small (h : Bounded P A) (α x b m r ν) :
    |(P α x b m r ν : ℝ)| ≤ Real.exp (Real.log A) := by
  apply le_trans _ (Real.le_exp_log _)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr (h α x b m r ν)

theorem Modulo.cast (h : Modulo q P Q) (α x b m r ν) :
    (P α x b m r ν : ZMod q) = (Q α x b m r ν : ZMod q) :=
  (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h α x b m r ν)

theorem Modulo.modulus {n : ℕ} (h : Modulo q P Q) (hn : n ∣ q) : Modulo n P Q :=
  fun _ _ _ _ _ _ => (h _ _ _ _ _ _).of_dvd (Int.natCast_dvd_natCast.mpr hn)

end Arithmetic

section Layers

variable [Fintype I] [Fintype O] [DecidableEq σ] [DecidableEq I] [DecidableEq O]
  {d : ℕ}

theorem wire_exists (R : Λ → σ → Transport.Layer I O d) (hd : 0 < d)
    (l : Λ) (x : σ → I) :
    ∃ y, Packet.wireNum (Packet.channelNum R) l y x ≠ 0 := by
  by_contra! hz
  have h := Packet.wire_left_rat R hd l x x
  simp [hz] at h

theorem masked_layer_ne [Nonempty I] (R' : Λ → σ → Transport.Layer I O d) (hd : 0 < d)
    {l : Λ} {j : J} {a b r : L} {s : E} (hf : F l j a b r s ≠ 0) :
    masked input output F (Packet.channelNum R') ≠ 0 := by
  let x : σ → I := fun _ => Classical.arbitrary I
  obtain ⟨y,hy⟩ := wire_exists R' hd l x
  exact masked_ne input output hf hy

end Layers

end Singmaster.Rectangle

