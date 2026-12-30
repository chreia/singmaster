module

public import Pascal.Decoder.TagBank
public import Pascal.Packet.Bank
public import Pascal.Rectangle.Tags

/-!
# The map on the fourth corner of the rectangle

A single linear map at each output mask acts on the packet coordinates
and the probe row. The ideal packet is the identity on the small packet
indices, multiplied by the product of the scalar transports.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Decoder

open Transport (Mask)
open Packet (reduceMask)
open Cuts (rectangle)

variable {K ι E U : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p A N : ℕ}

abbrev Operator (ι K E U : Type) [Field K] (p A N : ℕ) :=
  (Channel ι → Mask) → (Input ι p N → E → K) →ₗ[K] (Output ι p A → U → K)

def operator [Fintype E] [Fact p.Prime] [CharP K p]
    (A N : ℕ) (V : U → E → Pool ι K) : Operator ι K E U p A N :=
  fun ν => direct A N V (reduceMask p K ∘ ν)

variable {Λ σ I O L B W R S : Type}

/-- The central translation at each channel by the corresponding integral coordinate. -/
def shifted (ι : Type) (z : Λ → Fin 4 → ℤ) (base : S → Mask) :
    Λ → Channel ι → S → Mask :=
  fun l j b => Mask.central (z l j.2) * base b

def idealPacket [Fintype σ] [DecidableEq σ] [DecidableEq B]
    (T : Cuts.Bank K Λ σ I O B W R S) : Cuts.Packet K Λ (σ → I) (σ → B) (σ → O) (σ → B) :=
  fun l x i y v => (∏ j, T.transport l j (y j) (x j)) * (Pi.single i 1 : (σ → B) → K) v

/-- Apply the decoder while fixing the other right vertex. -/
def operate {J : Type} (D : Operator ι K E U p A N) (out : O → Mask)
    (Z : Cuts.Left (Channel ι → I) L (Output ι p A) L →
      Cuts.Middle Λ J (Channel ι → O) → Cuts.Right L (Input ι p N) E → K)
    (x : Cuts.Left (Channel ι → I) L (Output ι p A) L)
    (q : Cuts.Middle Λ J (Channel ι → O)) (r : Cuts.Right L (Output ι p A) U) : K :=
  D (out ∘ q.2.2) (fun v s => Z x q (r.1,v,s)) r.2.1 r.2.2

variable {J : Type}
variable {T : Cuts.Bank K Λ (Channel ι) I O (Packet.Small p A) (Packet.Ambient p N) R S}
variable (F : Cuts.Features K Λ J L L L E)
variable (G : Cuts.Features K Λ J L L L U)
variable (D : Operator ι K E U p A N) (out : O → Mask)
variable (k : ℕ)

/-- The target identity as equality of entire rectangle arrays. -/
def Operator.Target (D : Operator ι K E U p A N) (out : O → Mask)
    (T : Cuts.Bank K Λ (Channel ι) I O (Packet.Small p A) (Packet.Ambient p N) R S)
    (k : ℕ) (F : Cuts.Features K Λ J L L L E) (G : Cuts.Features K Λ J L L L U) : Prop :=
  operate D out (rectangle F T.source) - rectangle G (idealPacket T) =
    operate D out (rectangle F (T.error k))

/-- The helper identity uses exactly the same operator as the target. -/
def Operator.Helper (D : Operator ι K E U p A N) (out : O → Mask)
    (T : Cuts.Bank K Λ (Channel ι) I O (Packet.Small p A) (Packet.Ambient p N) R S)
    (k : ℕ) (F : Cuts.Features K Λ J L L L E) : Prop :=
  operate D out (rectangle F T.source) = operate D out (rectangle F (T.error k))

theorem target_of_columns
    (h : ∀ (x : Channel ι → I) (i : Output ι p A) (y : Channel ι → O)
        (l : Λ) (u : J) (a b c : L),
      D (out ∘ y) (Cuts.attach _ (F l u a b c) (T.source l x i y)) -
        (∏ j, T.transport l j (y j) (x j)) • Cuts.attach _ (G l u a b c) (Pi.single i 1) =
      D (out ∘ y) (Cuts.attach _ (F l u a b c) (T.error k l x i y))) :
    D.Target out T k F G := by
  funext x q r
  obtain ⟨⟨x,a⟩,i,b⟩ := x
  obtain ⟨l,u,y⟩ := q
  obtain ⟨c,j,s⟩ := r
  have he := congrFun (congrFun (h x i y l u a b c) j) s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Cuts.attach,
    LinearMap.coe_mk, AddHom.coe_mk] at he
  rw [mul_left_comm (∏ b, T.transport l b (y b) (x b))] at he
  exact he

theorem helper_of_columns
    (h : ∀ (x : Channel ι → I) (i : Output ι p A) (y : Channel ι → O)
        (l : Λ) (u : J) (a b c : L),
      D (out ∘ y) (Cuts.attach _ (F l u a b c) (T.source l x i y)) =
      D (out ∘ y) (Cuts.attach _ (F l u a b c) (T.error k l x i y))) :
    D.Helper out T k F := by
  funext x q r
  exact congrFun (congrFun (h x.1.1 x.2.1 q.2.2 q.1 q.2.1 x.1.2 x.2.2 r.1) r.2.1) r.2.2

end Singmaster.Decoder
