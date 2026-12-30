module

public import Pascal.Rectangle.Letters

/-!
# Integral bounds for the target and the helpers

A single bound on wire entries suffices. The remaining factors are
exactly the Taylor cost and the matrix maxima of the ordinary system.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle
open Products

variable {σ I O R S : Type} [Fintype σ] [DecidableEq R] [DecidableEq S]
  {x y M N e L k u J C D a v t T q : ℕ}
  {g f : Centers x y} {Z W : Label x y → σ → Matrix O I ℤ}
  (input : I → R) (output : O → S)

abbrev low (g : Centers x y) (Z : Label x y → σ → Matrix O I ℤ)
    (M N e L u J C D : ℕ) :=
  masked input output (integral g.point (interpolation x y J) (primary M N e L u C D) J) Z

abbrev high (g : Centers x y) (Z : Label x y → σ → Matrix O I ℤ)
    (M N e L k u J C D : ℕ) :=
  masked input output (integral g.point (interpolation x y J) (difference M N e L k u J C D) J) Z

theorem low_bound [Fintype (Probe M N e L u C D)]
    (hZ : ∀ l y x, (Packet.wireNum Z l y x).natAbs ≤ T) :
    Bounded (low input output g Z M N e L u J C D)
      (letter J T (g.primaryMax M N e L u J C D)) :=
  masked_bound input output (g.primary_bound) hZ

theorem high_bound [Fintype (Probe M N e L u C D)]
    (hZ : ∀ l y x, (Packet.wireNum Z l y x).natAbs ≤ T) :
    Bounded (high input output g Z M N e L k u J C D)
      (letter J T (g.ordinaryMax M N e L k u J C D)) :=
  masked_bound input output (g.rectangle_bound) hZ

theorem low_congruence (hg : OrdinaryTarget g M N e L k u J C D a t) :
    Modulo (guaranteed t L k u J D) (high input output g Z M N e L k u J C D)
      (low input output g Z M N e L u J C D) :=
  masked_modEq input output hg.rectangle_modEq (fun _ _ _ => .rfl)

theorem high_congruence (hf : OrdinaryHelper g f M N e L k u J C D v t (q^2))
    (hw : ∀ l y x, Packet.wireNum W l y x ≡ Packet.wireNum Z l y x [ZMOD (q : ℤ)]) :
    Modulo q (high input output f W M N e L k u J C D)
      (high input output g Z M N e L k u J C D) :=
  masked_modEq input output (fun l j a b c d =>
    (hf.rectangle_modEq l j a b c d).of_dvd
      (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (by decide)))) hw

variable [Fintype I] [Fintype O] [DecidableEq σ] [DecidableEq I] [DecidableEq O]
    [Nonempty I] {d c : ℕ}
    (R' : Label x y → σ → Transport.Layer I O d) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (h : OrdinaryShape x y M N e L k u J C D c)

def firstTag (hx : 0 < x) (hy : 0 < y) (J : ℕ) : Tag x y J :=
  ((⟨0,hx⟩,⟨0,hy⟩),zeroJet J)

include h hx hy hd in
theorem low_ne (hg : OrdinaryTarget g M N e L k u J C D a t) :
    low input output g (Packet.channelNum R') M N e L u J C D ≠ 0 := by
  obtain ⟨r,s,hrs⟩ := primary_at h hg (firstTag hx hy J)
  exact masked_layer_ne input output R' hd hrs

include h hx hy hd in
theorem high_ne (hg : OrdinaryTarget g M N e L k u J C D a t) :
    high input output g (Packet.channelNum R') M N e L k u J C D ≠ 0 := by
  obtain ⟨r,s,hrs⟩ := difference_at h hg (firstTag hx hy J)
  exact masked_layer_ne input output R' hd hrs

include h hx hy hd in
theorem helper_ne (hg : OrdinaryHelper g f M N e L k u J C D v t q) :
    high input output f (Packet.channelNum R') M N e L k u J C D ≠ 0 := by
  obtain ⟨r,s,hrs⟩ := helper_at h hg (firstTag hx hy J)
  exact masked_layer_ne input output R' hd hrs

end Singmaster.Rectangle

