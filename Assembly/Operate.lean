module

public import Bridge.Wiring
public import Pascal.Rectangle.Cell

/-!
# One local operation for both integral letters

The two exposed sites read the input mask and the output mask.
Only the exposed output site changes its ordinary probe index.
-/

@[expose] public section
open Finset hiding diag
noncomputable section
namespace Singmaster.Arithmetic
open Site (a u l m r t prod_sites)
open Stage (diag)

theorem diag_pair {V F : Type} [Fintype V] [DecidableEq V] [DecidableEq F]
    (p : ℕ) (x y : V) (b₀ : V → F) :
    reduce p (diag F {x,y}) b₀ = if b₀ x = b₀ y then 1 else 0 := by
  by_cases h : b₀ x = b₀ y <;> simp [reduce,diag,h,eq_comm (a := b₀ y) (b := b₀ x)]

namespace Screen

variable {σ I Λ J L E H A N D B : Type} {p : ℕ}

abbrev TaggedCell (σ I Λ J L E H : Type) := Rectangle.Cell σ I Λ J L E × H
abbrev atSite (σ I Λ J L E H : Type) := fun _ : Site => TaggedCell σ I Λ J L E H

local notation "X" => atSite σ I Λ J L E H
local notation "Y" => PacketAt X B

def withProbe (i : E) (b₀ : Site) (x : Y b₀) : X b₀ :=
  if b₀ = t then (Rectangle.probeAt x.1.1 i,x.1.2) else x.1

variable (input : I → A) (output : I → N)
    (F : (σ → A) → D → B → ZMod p)
    (Q : (σ → N) → Matrix (B × E) (D × E) (ZMod p))

def weight (d : D) (i : E) (b₀ : Site) (x : Y b₀) : ZMod p :=
  (if b₀ = a then F (input ∘ x.1.1.1.1) d x.2 else 1) *
  (if b₀ = t then Q (output ∘ x.1.1.1.2) (x.2,x.1.1.2.2.2.2) (d,i) else 1)

variable [Fintype E] [DecidableEq (TaggedCell σ I Λ J L E H)]

def kernel (i₀ : E) (d : D) : Kernel X Y (ZMod p) :=
  pivot t i₀ (fun i => pullK (withProbe i) (weight input output F Q d i))

theorem localPair (i₀ : E) :
    LocalPair a t (kernel (H := H) (Λ := Λ) (J := J) (L := L) input output F Q i₀) := by
  intro b₀ hv d y x
  have hv' : b₀ ≠ a ∧ b₀ ≠ t := by simpa using hv
  simp [kernel,pivot,pullK,withProbe,weight,hv'.1,hv'.2]

variable [Fintype D] [Fintype (TaggedCell σ I Λ J L E H)]

theorem compute (i₀ : E) (T : Arr X ℤ) (y : ∀ b₀, Y b₀) :
    operate (kernel input output F Q i₀) (reduce p T) y =
      ∑ d : D, ∑ i : E, F (input ∘ (y a).1.1.1.1) d (y a).2 *
        Q (output ∘ (y t).1.1.1.2) ((y t).2,(y t).1.1.2.2.2.2) (d,i) *
          (T (fun b₀ => withProbe i b₀ (y b₀)) : ZMod p) := by
  unfold operate kernel Arr
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro d _
  rw [act_pivot, Finset.sum_apply]
  · apply sum_congr rfl
    intro i _
    rw [act_pull]
    unfold pull
    rw [prod_sites]
    simp [weight,reduce]
  · intro b₀ hv i
    funext b x
    simp [pullK,withProbe,weight,hv]

variable [Fintype σ] [DecidableEq A] [DecidableEq N] [Fact p.Prime]

def pile (O : H → Cuts.Features ℤ Λ J L L L E) (Z : H → Λ → σ → Matrix I I ℤ) :
    Arr X ℤ :=
  stack m (fun h z => Rectangle.cellValue input output (O h) (Z h)
    (z a) (z u) (z l) (z m) (z r) (z t))

theorem on_pile (i₀ : E)
    (O : H → Cuts.Features ℤ Λ J L L L E) (Z : H → Λ → σ → Matrix I I ℤ)
    (y : ∀ b₀, Y b₀) :
    operate (kernel input output F Q i₀) (reduce p (pile input output O Z)) y =
      Rectangle.cellTest input output F Q (O (y m).1.2) (Z (y m).1.2)
        (y a).1.1 (y u).1.1 (y l).1.1 (y m).1.1 (y r).1.1 (y t).1.1 (y a).2 (y t).2 := by
  rw [compute]
  rfl

omit [Fintype E] [DecidableEq (TaggedCell σ I Λ J L E H)] [Fintype (TaggedCell σ I Λ J L E H)] in
theorem pile_ideal [DecidableEq B]
    (O : H → Cuts.Features ℤ Λ J L L L E) (Z : H → Λ → σ → Matrix I I ℤ)
    (y : ∀ b₀, Y b₀) :
    pair (reduce p (pile input output O Z)) (reduce p (diag B {a,t})) y =
      (Rectangle.cellValue input output (O (y m).1.2) (Z (y m).1.2)
        (y a).1.1 (y u).1.1 (y l).1.1 (y m).1.1 (y r).1.1 (y t).1.1 : ZMod p) *
        if (y a).2 = (y t).2 then 1 else 0 := by
  unfold pair
  rw [diag_pair]
  rfl

end Screen
end Singmaster.Arithmetic
