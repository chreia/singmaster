module

public import Pascal.MixedDecoder.Units
public import Pascal.Displacement.PrepareFamily
public import Wide.Growing.Available

/-!
# Existence at every sufficiently large characteristic
-/

@[expose] public section
namespace Singmaster.MixedDecoder

open Products FixedWide Growing
open Products.Plan.BankReady (Channels)
open Polarization (Signs)
open Polarization.Witt (Extension Polarizes Scalar)
open Decoder (Coded Admits Planned)
open Contact.Elimination (contactBudget)
open Displacement (index extra W target auxiliary ordinary)

variable {σ : Plan} {a b x y C₀ D p : ℕ} {h : Directions.Shift a b x y}
    {A : Channels σ → Inputs 0 → ℤ}

theorem coded [Fact p.Prime] (s : Displacement.Prepared σ h)
    (hA : Signs A) (hc : 1000*(C₀+σ.D+1) ≤ σ.C) (hq : σ.channelCost ≤ σ.Q)
    (hsep : extra σ a b < p)
    (hU : let e := extra σ a b
      Units σ (W a b y) (a+b+3*e) (a+e) (b+2*e) (b+e) C₀ p (target a b x y e))
    {T : Scalar (Inputs 0) (ZMod p) →ₗ[ZMod p] Scalar (Channels σ) (ZMod p)}
    (hp : Polarizes A (bracket σ (W a b y) C₀*p) (aperture σ (W a b y)) p T) :
    ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p (W a b y) (index σ a b) (index σ a b),
      Coded (s.family hA) Φ := by
  let k := index σ a b
  let t := W a b y
  have hM : extra σ a b + 1 ≤ a+b+3*extra σ a b := by
    rw [s.extra_eq]
    exact s.labels_le
  have hk : 0 < σ.side k := by
    rw [show k = index σ a b from rfl, s.side_extra]
    omega
  let _ : Fintype (Subtype (firstRows (σ.side k) (σ.side k) σ.e σ.blocks (σ.power t) σ.D)) :=
    (Decoder.firstRows_finite σ.blocks (σ.power t) σ.D hk hk σ.weight).fintype
  let _ : Fintype (Subtype (secondRows (σ.side k) (σ.side k) σ.e σ.blocks (σ.power t) σ.C)) :=
    (Decoder.secondRows_finite σ.blocks (σ.power t) σ.C hk hk σ.weight).fintype
  obtain ⟨V,ht,hh⟩ := hU.witness s.ready hc (MixedGeometry.target_x _ _ _ _ hsep)
    (MixedGeometry.target_y _ _ _ _ hsep) hM s.side_extra hp
  refine Decoder.coded_of_rows (s.family hA) V ⟨_,MixedGeometry.castPoint _ _,ht⟩ ?_
    (packet_size σ t p) (channel_size s.ready hq p)
  intro ℓ
  exact ⟨_,MixedGeometry.castPoint _ _,hh (auxiliary a b x y _ (ℓ.val^2))
    (MixedGeometry.helper_center_all _ _ _ _ _ _)⟩

theorem available (s : Displacement.Prepared σ h)
    (ha : 0 < a) (hb : 0 < b) (hlarge : 200000000*contactBudget ≤ a+b)
    (hx : (a+b)^(MixedGrid.exponent contactBudget) < x)
    (hA : Signs A) (hD : 6*contactBudget+6 ≤ D) (hd : σ.D = D+382)
    (hL : 2*MixedPair.totalBudget contactBudget D ≤ σ.e)
    (hcap : 4*MixedPair.totalBudget contactBudget D + 2*(D+382) + 8 ≤ C₀)
    (hc : 1000*(C₀+σ.D+1) ≤ σ.C) (hq : σ.channelCost ≤ σ.Q)
    (he : Extension A (bracket σ (W a b y) C₀) (aperture σ (W a b y))) :
    Admits (s.family hA) := by
  obtain ⟨P,hP⟩ := he
  let e := extra σ a b
  let R := MixedGrid.threshold contactBudget (a+b+3*e) x y
  have he' : e ≤ a+b := by rw [show e = extra σ a b from rfl,s.extra_eq]; exact s.frame.le
  refine ⟨max (max P R) e,?_⟩
  intro p _ hp
  simp only [max_lt_iff] at hp
  obtain ⟨T,hT⟩ := hP p hp.1.1.le
  exact coded s hA hc hq hp.2 (window ha hb h he' hlarge hx hp.1.2 hD hd hL hcap) hT

end Singmaster.MixedDecoder
