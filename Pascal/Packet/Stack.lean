module

public import Pascal.Packet.EndpointHeight

/-!
# One repair for the whole helper stack

A helper tag and a center label are read together as one bank label.
All tags share the same prefix, so the common rank is charged only once.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Transport.Pass

open Singmaster.Packet Fintype

variable {D L q o n c p A a B : ℕ} {Λ H : Type*} {s t : ℚ}
    (P : Pass D L q o n) (R : Route D L q c) (ι : Type*)
    (hi : R.first^4 ∣ D) (hf : P.outer.first^4 ∣ D)

def stackSteps (m : H → ℕ) (z : Λ → Fin 4 → ℤ) (w : H → Λ → Fin 4 → ℤ)
    (l : H × Λ) (j : ι × Fin 4) : Layer P.Index P.Index P.helperDen :=
  P.individualHelpers ι (m l.1) z (w l.1) l.2 j

def stackMatrices (m : H → ℕ) (z : Λ → Fin 4 → ℤ) (w : H → Λ → Fin 4 → ℤ)
    (l : H × Λ) (j : ι × Fin 4) : Matrix P.Index P.Index ℤ :=
  P.helperMatrices R ι (m l.1) z (w l.1) l.2 j

def stackBank (p A : ℕ) [Fact p.Prime] (m : H → ℕ)
    (z : Λ → Fin 4 → ℤ) (w : H → Λ → Fin 4 → ℤ) :=
  packetBank p (L*q*p) (A*p) (ZMod p) (P.read hi) (P.read hf)
    Subtype.val (P.centers ι (fun l : H × Λ => w l.1 l.2))
    (P.stackMatrices R ι m z w) (fun _ _ => 1)

variable [Fact p.Prime] {m : H → ℕ} {z : Λ → Fin 4 → ℤ} {w : H → Λ → Fin 4 → ℤ}

theorem stack_repair
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (hh : ∀ u, P.AtHelper p A (m u) B s)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (hw : ∀ u l j, (w u l j).natAbs ≤ P.middle.first)
    (he : ∀ u l j, w u l j ≡ z l j [ZMOD (↑((m u)^2 : ℕ) : ℤ)]) :
    Nonempty ((P.stackBank R ι hi hf p A m z w).Repair
      (allowance p (L*q*p) (A*p) (card P.Index) t)
      (allowance p (L*q*p) (A*p) (card P.Index) s)) := by
  refine pathLayer_repair (p := p) (A := A*p) (N := L*q*p) (K := ZMod p)
    (P := fun _ => P.common R) (T := P.stackSteps ι m z w) (P.read hi) (P.read hf)
    Subtype.val (P.centers ι (fun l : H × Λ => w l.1 l.2)) (fun _ => P.start)
    (h := a) (t := t) (b := B) (s := s) (fun _ => hp) ?_
  rintro ⟨u,l⟩ j
  have hi' := (hh u _ _ (hz l j.2) (hw u l j.2) (he u l j.2)).2
  rw [P.finish_eq hf] at hi'
  exact hi'

variable [Fintype ι] [DecidableEq ι]

theorem stack_error (k : ℕ) (u : H) (l : Λ) :
    (P.stackBank R ι hi hf p A m z w).error k (u,l) =
      (P.helperBank R ι hi hf p A (m u) z (w u)).error k l := rfl

omit [DecidableEq ι] in
theorem stack_transport (u : H) (l : Λ) (y x : P.Wires ι) :
    (∏ j, (P.stackBank R ι hi hf p A m z w).transport (u,l) j (y j) (x j)) =
      (P.helperNum R ι (m u) z (w u) l y x : ZMod p) :=
  P.helper_transport (A := A) R ι hi hf z (w u) l y x

end Singmaster.Transport.Pass

