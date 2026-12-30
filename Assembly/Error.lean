module

public import Assembly.Operate
public import Assembly.Cuts

/-!
# Applying the output map to the error array

Two independent local sums cost no additional diagonal. The wire
from the left endpoint identifies the small input packet at the
lower left corner.
-/

@[expose] public section
open Finset hiding diag
noncomputable section
namespace Singmaster.Arithmetic
open Site (a u l m r t prod_sites)
open Stage (diag five Five)

theorem Stage.Short.two_pivots
    {V B D : Type} [Fintype V] [DecidableEq V] [Fintype B] [Fintype D]
    {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {p k : ℕ} [NeZero p] {s : Stage V} {x e : ℝ} {T : Arr X (ZMod p)}
    (h : s.Short k T x e) (b c : V) (i₀ : B) (j₀ : D)
    (f : B → D → ∀ q, Y q → X q)
    (w : D → ∀ q, Y q → ZMod p)
    (hb : ∀ q, q ≠ b → ∀ i j, f i j q = f i₀ j q)
    (hc : ∀ q, q ≠ c → ∀ i j, f i j q = f i j₀ q)
    (hw : ∀ q, q ≠ c → ∀ j, w j q = w j₀ q) :
    s.Short k (X := Y) (fun y => ∑ i, ∑ j, (∏ q, w j q (y q)) *
      T (fun q => f i j q (y q))) x e := by
  classical
  let K (i : B) (j : D) := pullK (f i j) (w j)
  have hK (i : B) (q : V) (hq : q ≠ c) (j : D) : K i j q = K i j₀ q := by
    funext a' d'
    simp only [K,pullK,hc q hq i j,hw q hq j]
  have hL (q : V) (hq : q ≠ b) (i : B) :
      pivot c j₀ (K i) q = pivot c j₀ (K i₀) q := by
    funext a' d'
    simp only [K,pivot,pullK,hb q hq i]
  have hu := h.map (pivot b i₀ fun i => pivot c j₀ (K i))
  rw [act_pivot _ _ _ hL] at hu
  convert hu using 1
  funext y
  unfold Arr
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [act_pivot _ _ _ (hK i),Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  exact (congrFun (act_pull (f i j) (w j) T) y).symm

namespace Screen

variable {σ I Λ Γ J L E H A N D B : Type} {p k : ℕ} [Fact p.Prime]

abbrev Source (σ I Γ J L E A N D B : Type) :=
  ((Five (B × L) ((σ → I) × L) (Cuts.Middle Γ J (σ → I)) L (D × E)
    × B) × (σ → A)) × (σ → N)

local notation "X" => atSite σ I Λ J L E H
local notation "Y" => PacketAt X B
local notation "Z" => Source σ I Γ J L E A N D B

variable (input : I → A) (output : I → N)
    (Q : (σ → N) → Matrix (B × E) (D × E) (ZMod p))
    (rd : H → Λ → Γ)

def route (d₀ : D × E) (i : B) (d : D × E) (q : Site) (y : Y q) : Z :=
  let z := y.1.1
  let i' := if q = u then i else y.2
  let d' := if q = t then d else d₀
  let mid := (rd y.1.2 z.2.1.1,z.2.1.2,z.1.2)
  let left := (z.1.1,z.2.2.1.1)
  let five' := ((i',z.2.2.1.2),((d',left),mid),z.2.2.2.1)
  (((five',i'),input ∘ z.1.1),output ∘ z.1.2)

def coefficient (d : D × E) (q : Site) (y : Y q) : ZMod p :=
  if q = t then Q (output ∘ y.1.1.1.2) (y.2,y.1.1.2.2.2.2) d else 1

variable [Fintype σ] [DecidableEq σ] [DecidableEq A] [DecidableEq N]
    [Fintype D] [Fintype E] (T : Rectangle.ErrorArray σ I I Γ J L E B D (ZMod p))

def errorOut : Arr Y (ZMod p) :=
  fun y => Rectangle.testError input output Q T (input ∘ (y a).1.1.1.1)
    ((y l).1.1.1.1,(y l).1.1.2.2.1.1) (y u).1.1.2.2.1.2
    (rd (y m).1.2 (y m).1.1.2.1.1,(y m).1.1.2.1.2,(y m).1.1.1.2)
    (y r).1.1.2.2.2.1 (output ∘ (y t).1.1.1.2,(y t).1.1.2.2.2.2) (y a).2 (y t).2

variable [Fintype B] [DecidableEq B] [Nonempty B] [Nonempty D] [Nonempty E]
    [Fintype I] [Fintype Γ] [Fintype J] [Fintype L] [Fintype A] [Fintype N]
    [Fintype (TaggedCell σ I Λ J L E H)]

theorem error_short {s : Stage Site} {x e : ℝ}
    (ht : s.Short k (five u l m r t T) x e) :
    s.Short k (errorOut (Λ := Λ) input output Q rd T)
      (x + s.leg a u B + s.leg a l (σ → A) + s.leg m t (σ → N)) e := by
  let i₀ := Classical.arbitrary B
  let d₀ := Classical.arbitrary (D × E)
  have hh := ((ht.attach (Stage.upper_reduce (T := diag B {a,u}))).attach
    (Stage.upper_reduce (T := diag (σ → A) {a,l}))).attach
      (Stage.upper_reduce (T := diag (σ → N) {m,t}))
  rw [Stage.cost_wire,Stage.cost_wire,Stage.cost_wire] at hh
  have hz := hh.two_pivots («Y» := Y) u t i₀ d₀ (route input output rd d₀)
      (coefficient output Q)
      (by intro q hq i j; funext y; simp [route,hq])
      (by intro q hq i j; funext y; simp [route,hq])
      (by intro q hq j; funext y; simp [coefficient,hq])
  unfold Stage.leg
  convert hz using 1
  funext y
  unfold errorOut
  rw [Rectangle.testError_pivots]
  refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
  rw [prod_sites]
  simp only [pair,diag_pair]
  simp [route,coefficient,five,eq_comm (a := output ∘ (y m).1.1.1.2)
    (b := output ∘ (y t).1.1.1.2)]

end Screen
end Singmaster.Arithmetic
