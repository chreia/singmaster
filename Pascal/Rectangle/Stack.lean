module

public import Pascal.Rectangle.Test
public import Pascal.Decoder.Wiring

/-!
# Stacking the helper index at the middle vertex

The same decoder applies after combining any family of centers.
The rank of a common repair is preserved when the centers are
restricted to a subfamily.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Decoder Products
open Transport (Mask)

variable {K σ Λ Λ' I O B A R S L E J U ι H : Type} [Field K]

def tagEquiv (H Λ J Y : Type) :
    Cuts.Middle Λ J Y × H ≃ Cuts.Middle (H × Λ) J Y where
  toFun q := ((q.2,q.1.1),q.1.2)
  invFun q := ((q.1.2,q.2),q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def stackMatrices (Z : H → Λ → σ → Matrix O I ℤ) (l : H × Λ) := Z l.1 l.2

theorem masked_stack [Fintype σ] [DecidableEq R] [DecidableEq S]
    (input : I → R) (output : O → S)
    (F : H → Cuts.Features ℤ Λ J L L L E) (Z : H → Λ → σ → Matrix O I ℤ)
    (α x b m r ν) :
    masked input output (fun l : H × Λ => F l.1 l.2) (stackMatrices Z) α x b
      (tagEquiv H Λ J (σ → O) m) r ν =
        masked input output (F m.2) (Z m.2) α x b m.1 r ν := rfl

def restrictBank (T : Cuts.Bank K Λ σ I O B A R S) (e : Λ' → Λ) :
    Cuts.Bank K Λ' σ I O B A R S where
  transport := T.transport ∘ e
  input := T.input
  output := T.output
  F := T.F
  G := T.G ∘ e

def restrictRepair {T : Cuts.Bank K Λ σ I O B A R S} {r s : ℕ}
    (D : T.Repair r s) (e : Λ' → Λ) :
    (restrictBank T e).Repair r s where
  common := D.common ∘ e
  individual := D.individual ∘ e
  split l := D.split (e l)
  shared b := (D.shared b).pull id (fun q : Λ' × O × A => (e q.1,q.2))
  separate l := D.separate (e l)

variable [Fintype ι] [DecidableEq ι]
    {p a N k n : ℕ} {D : Operator ι K E U p a N} {out : O → Mask}
    {T : Cuts.Bank K (H × Λ) (Channel ι) I O (Packet.Small p a) (Packet.Ambient p N) R S}
    {F : Cuts.Features K (H × Λ) J L L L E}

theorem stack_helper
    (h : ∀ i : H, D.Helper out (restrictBank T (fun l => (i,l))) k (fun l => F (i,l))) :
    D.Helper out T k F := by
  funext x q r
  exact congrFun (congrFun (congrFun (h q.1.1) x) (q.1.2,q.2)) r


section Inputs

variable [Fact p.Prime] [CharP K p]
    {t n₁ n₂ m₁ m₂ r s e u L' C D' : ℕ}
    {h : Left t n₁ m₁} {h' : Left t n₂ m₂} {hr : r ≤ m₁} {hs : s ≤ m₂}
    {Φ : WindowOperator ι K p a N (r+1) (s+1) (m₁+r) (m₂+s) e L' u n C D'}

abbrev targetPoints (h : Left t n₁ m₁) (h' : Left t n₂ m₂)
    (hr : r ≤ m₁) (hs : s ≤ m₂) := (targetGrid h h' hr hs ℤ).point

def squareDecoder (Φ : WindowOperator ι K p a N (r+1) (s+1) (m₁+r) (m₂+s) e L' u n C D')
    (h : Left t n₁ m₁) (h' : Left t n₂ m₂) (hr : r ≤ m₁) (hs : s ≤ m₂) :=
  Φ.project (castMatrix K (raw (targetPoints h h' hr hs)
    (primary (m₁+r) (m₂+s) e L' u C D') n))

variable (b : Bundle h h' hr hs e L' k u n C D' Φ)
    (input : I → R) (output : O → S) (source : R → Mask) (base : S → Mask)

include b in
theorem square_target (Z : Label (r+1) (s+1) → Channel ι → Matrix O I ℤ) :
    let z := targetPoints h h' hr hs
    let Y := actual K z (interpolation (r+1) (s+1) n) (primary (m₁+r) (m₂+s) e L' u C D') n
    (squareDecoder Φ h h' hr hs).Target (base ∘ output)
      (Packet.packetBank p N a K input output source (shifted ι z base) Z (fun _ _ => 1))
      k Y Y :=
  (b.target input output source base Z (fun _ _ => 1)).primary

include b in
theorem square_helpers (q : H → ℕ) (hq : ∀ i, 0 < q i) (hc : ∀ i, (q i).Coprime t)
    (Z : H × Label (r+1) (s+1) → Channel ι → Matrix O I ℤ) :
    let z := stacked (fun i => helperGrid h h' hr hs ℤ (hq i) (hc i))
    let Y := actual K z (interpolation (r+1) (s+1) n)
      (difference (m₁+r) (m₂+s) e L' k u n C D') n
    (squareDecoder Φ h h' hr hs).Helper (base ∘ output)
      (Packet.packetBank p N a K input output source (shifted ι z base) Z (fun _ _ => 1))
      k Y := by
  apply stack_helper
  intro i
  exact (b.helper (hq i) (hc i) input output source base (fun l => Z (i,l))
    (fun _ _ => 1)).project _

end Inputs

end Singmaster.Rectangle

