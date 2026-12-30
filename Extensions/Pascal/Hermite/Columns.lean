module

public import Pascal.Hermite.Triangular
public import Pascal.Packet.Line

/-!
# Exact transport on the packet columns

The input and output samples lie in their respective packets.
The common projection recovers the full sample on both sides, so
each column of this form is in the discrepancy kernel.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Products Singmaster.Transport Polynomial
open Singmaster.Packet hiding action sample

variable {m ν p N A : ℕ} [Fact p.Prime]

/-- Full sections are retained throughout transport. -/
def maskSection (p N A : ℕ) [Fact p.Prime] (g : Mask) :
    (Allowed p N A → ZMod p) →ₗ[ZMod p] (Ambient p N → ZMod p) :=
  fullSection N A (reduceMask p (ZMod p) g)

def observe (A : ℕ) (x : Index m ν → Ambient p N → ZMod p) :
    Index m ν → Allowed p N A → ZMod p :=
  fun i => fullProject (x i)

theorem observe_section {G : Index m ν → Mask} {x : Index m ν → Ambient p N → ZMod p}
    (h : ∀ i, x i ∈ packet N A (reduceMask p (ZMod p) (G i))) :
    sections (maskSection p N A) G (observe A x) = x :=
  funext fun i => fullSection_project _ (h i)

theorem observe_action (A : ℕ) (R : Matrix (Index m ν) (Index m ν) ℤ)
    (x : Index m ν → Ambient p N → ZMod p) :
    action (ZMod p) _ R (observe A x) = observe A (action (ZMod p) _ R x) := by
  funext j a
  simp only [action, observe, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, fullProject_apply]

theorem observe_ker {G H : Index m ν → Mask} {R : Matrix (Index m ν) (Index m ν) ℤ}
    {x : Index m ν → Ambient p N → ZMod p}
    (hx : ∀ i, x i ∈ packet N A (reduceMask p (ZMod p) (G i)))
    (hy : ∀ i, action (ZMod p) _ R x i ∈ packet N A (reduceMask p (ZMod p) (H i))) :
    discrepancy (maskSection p N A) G H R (observe A x) = 0 := by
  rw [discrepancy, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    observe_section hx, observe_action, observe_section hy, sub_self]

def data (m ν : ℕ) (s : ℤ) (w : Ambient p N → (ZMod p)[X]) :
    Index m ν → Ambient p N → ZMod p :=
  fun i a => sample (s : ZMod p) i (w a)

def Travels (A ν : ℕ) (g : Mask) (b : Bool) (w : Ambient p N → (ZMod p)[X]) : Prop :=
  ∀ (s : ℤ) (k : ℕ), k < ν →
    (fun a => (translate (s : ZMod p) (w a)).coeff k) ∈
      packet N A (reduceMask p (ZMod p) (g * Mask.axis b s))

variable {g : Mask} {b : Bool} {w : Ambient p N → (ZMod p)[X]}

theorem Travels.mem (hw : Travels A ν g b w) (s : ℤ) (i : Index m ν) :
    data m ν s w i ∈ packet N A (reduceMask p (ZMod p) (lineList m ν g b s i)) := by
  change (fun a => sample (s : ZMod p) i (w a)) ∈ _
  simpa only [sample, Int.cast_add, Int.cast_natCast, lineList] using
    hw ((i.1.val : ℤ) + s) i.2.val i.2.isLt

theorem data_transport (hmp : m ≤ p) (hd : ∀ a, (w a).natDegree < m*ν) (t : ℤ) :
    action (ZMod p) _ (num m ν t) (data m ν 0 w) =
      (den m ν : ZMod p) • data m ν t w := by
  funext j a
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, data, Int.cast_zero]
  exact transport_sample (natCast_injective_below _ hmp) (hd a) t j

theorem Travels.kernel (hw : Travels A ν g b w) (hmp : m ≤ p)
    (hd : ∀ a, (w a).natDegree < m*ν) (t : ℤ) :
    discrepancy (maskSection p N A) (lineList m ν g b 0) (lineList m ν g b t)
      (num m ν t) (observe A (data m ν 0 w)) = 0 := by
  apply observe_ker (hw.mem 0)
  intro i
  rw [data_transport hmp hd, Pi.smul_apply]
  exact Submodule.smul_mem _ _ (hw.mem t i)

theorem Travels.times (hw : Travels A ν g b w) (f : (ZMod p)[X]) :
    Travels A ν g b (fun a => f * w a) := by
  intro s k hk
  simp only [map_mul (translate (s : ZMod p))]
  exact sample_factor _ _ (translate (s : ZMod p) ∘ w) _
    (fun d hd => hw s d (hd.trans_lt hk))

end Singmaster.Hermite
