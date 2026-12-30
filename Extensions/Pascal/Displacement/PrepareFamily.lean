module

public import Pascal.Displacement.PrepareShift
public import Wide.Growing.Family
public import Pascal.Rectangle.Bridge

/-!
# A scheduled family for the mixed products

The shift alphabet uses the decoder's zero-digit input and the four
ordinary integer coordinates. The two floor divisions agree, so the
schedule uses the original mixed grid without reindexing its points.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Displacement

open Products
open Products.Plan.BankReady (Channels Label)
open FixedWide (Inputs)
open Polarization (Signs)

def index (σ : Plan) (a b : ℕ) := a+b+2*((a+b)/(σ.r-2))

def extra (σ : Plan) (a b : ℕ) := index σ a b / σ.r

theorem cast_point (K : Type*) [Field K] {e : ℕ} (F : Rows e) :
    Rectangle.castPoint K (ordinary ℤ F).point = (ordinary K F).point :=
  funext fun i => funext (ordinary_cast K F i)

namespace Prepared

variable {σ : Plan} {a b x y : ℕ} {h : Directions.Shift a b x y}
    (s : Prepared σ h) {A : Channels σ → Inputs 0 → ℤ}

include s

theorem extra_eq : extra σ a b = (a+b)/(σ.r-2) :=
  index_div _ ((by decide : 3 ≤ 5).trans s.frame.large)

theorem labels : σ.labels (index σ a b) = (a+b)/(σ.r-2)+1 := congrArg (·+1) s.extra_eq

theorem side : σ.side (index σ a b) = a+b+3*((a+b)/(σ.r-2)) :=
  index_side _ ((by decide : 3 ≤ 5).trans s.frame.large)

theorem side_extra : σ.side (index σ a b) = a+b+3*extra σ a b := by rw [s.side,s.extra_eq]

theorem frame_extra : Frame a b x (extra σ a b) σ.r := by rw [s.extra_eq]; exact s.frame

theorem main_valid : Valid a b (extra σ a b) (target a b x y (extra σ a b)) := by
  rw [s.extra_eq]
  exact s.target_valid

theorem aux_valid (p : Plan.Sample (W a b y)) :
    Valid a b (extra σ a b) (auxiliary a b x y (extra σ a b) (p.val^2)) := by
  rw [s.extra_eq]
  exact s.auxiliary_valid p

theorem scheduled_shape :
    let k := index σ a b
    let t := W a b y
    OrdinaryShape (σ.labels k) (σ.labels k) (σ.side k) (σ.side k) σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D σ.ratio := by
  dsimp only
  rw [s.labels,s.side]
  exact s.shape

theorem scheduled_sizes :
    let k := index σ a b
    let t := W a b y
    AlphabetSizes (σ.labels k) (σ.labels k) (σ.side k) (σ.side k) σ.e σ.blocks
      (σ.power t) (σ.jet t) σ.C σ.D (dataHeight t) := by
  dsimp only
  rw [s.labels,s.side]
  exact s.sizes

theorem scheduled_target :
    let k := index σ a b
    let t := W a b y
    OrdinaryTarget (ordinary ℤ (target a b x y (extra σ a b))) (σ.side k) (σ.side k)
      σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.a t := by
  dsimp only
  rw [s.side,s.extra_eq]
  exact s.center

theorem scheduled_helper (p : Plan.Sample (W a b y)) :
    let k := index σ a b
    let t := W a b y
    OrdinaryHelper (ordinary ℤ (target a b x y (extra σ a b)))
      (ordinary ℤ (auxiliary a b x y (extra σ a b) (p.val^2)))
      (σ.side k) (σ.side k) σ.e σ.blocks σ.errors (σ.power t) (σ.jet t)
      σ.C σ.D σ.helper t (p.val^2) := by
  dsimp only
  rw [s.side,s.extra_eq]
  exact s.helper p

theorem main_cap (hA : Signs A)
    (i : Label σ (index σ a b) (index σ a b)) (k : Channels σ) :
    (signed A (target a b x y (extra σ a b)) i k).natAbs ≤ 2^(depth (W a b y) σ.v) := by
  have hp := signed_target h s.frame_extra ((by decide : 2 ≤ 900).trans σ.target_large)
    s.window_target hA i k
  have hu := coordinate_cap (W_pos _ _ _) s.ready.target_fit σ.target_depth hp
  exact (Nat.le_succ _).trans hu.le

theorem aux_cap (hA : Signs A) (p : Plan.Sample (W a b y))
    (i : Label σ (index σ a b) (index σ a b)) (k : Channels σ) :
    (signed A (auxiliary a b x y (extra σ a b) (p.val^2)) i k).natAbs ≤
      2^(depth (W a b y) σ.inner) := by
  obtain ⟨hl,hu,_⟩ := s.modulus p
  have hq : 16 ≤ p.val^2 := (by decide : 16 ≤ 24).trans (s.ready.bits_large.trans hl)
  have hM : 2 ≤ a+b+3*extra σ a b := by have := s.frame_extra.positive; omega
  have hm : a+b+3*extra σ a b ≤ p.val^2 := by rw [s.extra_eq]; exact s.side_bits.trans hl
  have hh := signed_le hA (auxiliary a b x y (extra σ a b) (p.val^2)) i k
    (helper_small x y σ.weight hM hq hm i)
  have hb : (5*helperBase (a+b+3*extra σ a b) (p.val^2) σ.e)^σ.helper ≤ W a b y := by
    rw [s.extra_eq]
    exact s.margin hu
  have hc := coordinate_cap (W_pos _ _ _) s.ready.depth_fit σ.helper_depth
    ((Nat.pow_le_pow_left hh σ.helper).trans hb)
  exact (Nat.le_succ _).trans hc.le

theorem congruent (A : Channels σ → Inputs 0 → ℤ) (p : Plan.Sample (W a b y))
    (i : Label σ (index σ a b) (index σ a b)) (k : Channels σ) :
    signed A (auxiliary a b x y (extra σ a b) (p.val^2)) i k ≡
      signed A (target a b x y (extra σ a b)) i k [ZMOD (↑(p.val^2 : ℕ) : ℤ)] :=
  signed_congruent A i k ((s.scheduled_helper p).congruent i)

def family (s : Prepared σ h) (hA : Signs A) :
    σ.Family (W a b y) (index σ a b) (index σ a b) where
  target := ordinary ℤ (target a b x y (extra σ a b))
  auxiliary p := ordinary ℤ (auxiliary a b x y (extra σ a b) (p.val^2))
  mainShift := signed A (target a b x y (extra σ a b))
  auxShift p := signed A (auxiliary a b x y (extra σ a b) (p.val^2))
  ready := s.ready
  shape := s.scheduled_shape
  sizes := s.scheduled_sizes
  center := s.scheduled_target
  helper := s.scheduled_helper
  main_cap := s.main_cap hA
  aux_cap := s.aux_cap hA
  shift_congruent := s.congruent A

theorem main_cast (hA : Signs A) (K : Type*) [Field K] :
    Rectangle.castPoint K (s.family hA).target.point =
      (ordinary K (target a b x y (extra σ a b))).point :=
  cast_point K _

theorem aux_cast (hA : Signs A) (K : Type*) [Field K] (p : Plan.Sample (W a b y)) :
    Rectangle.castPoint K ((s.family hA).auxiliary p).point =
      (ordinary K (auxiliary a b x y (extra σ a b) (p.val^2))).point :=
  cast_point K _

end Prepared
end Singmaster.Displacement
