module

public import Pascal.Packet.Integral

/-!
# Center-indexed integral transports

Each entry on the middle wire is a product of the integer channel
entries. The inverse uses a single inverse denominator per center.
Both are independent of the Taylor orders at that center.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Matrix

variable {Λ σ X Y M B K : Type*} [Fintype σ]
  {p d e q H : ℕ}

/-- The integral entries of the entire wire at each center. -/
def wireNum (Z : Λ → σ → Matrix Y X ℤ) (l : Λ) (y : σ → Y) (x : σ → X) : ℤ :=
  ∏ i, Z l i (y i) (x i)

theorem wire_modEq {Z Z' : Λ → σ → Matrix Y X ℤ}
    (h : ∀ l i, Matches q (Z l i) (Z' l i))
    (l : Λ) (y : σ → Y) (x : σ → X) :
    wireNum Z l y x ≡ wireNum Z' l y x [ZMOD (q : ℤ)] :=
  Int.ModEq.prod fun i _ => h l i (y i) (x i)

theorem wire_bank [Field K] [Fact p.Prime] [CharP K p]
    (N a : ℕ) (input : X → M) (output : Y → B) (source : M → Mask)
    (target : Λ → σ → B → Mask) (Z : Λ → σ → Matrix Y X ℤ)
    (l : Λ) (y : σ → Y) (x : σ → X) :
    let T := packetBank p N a K input output source target Z (fun _ _ => 1)
    (∏ i, T.transport l i (y i) (x i)) = (wireNum Z l y x : K) := by
  simp only [packetBank, one_mul, wireNum, Int.cast_prod]

variable [Fintype X] [DecidableEq σ]

theorem wire_rows {Z : Λ → σ → Matrix Y X ℤ} (h : ∀ l i, RowBound (Z l i) H)
    (l : Λ) (y : σ → Y) :
    ∑ x : σ → X, (wireNum Z l y x).natAbs ≤ H ^ Fintype.card σ := by
  simpa only [Finset.prod_const, Finset.card_univ, wireNum, tensorNum, of_apply] using
    (tensor_rows (H := fun _ => H) (R := Z l) (h l) y)

theorem wire_entry {Z : Λ → σ → Matrix Y X ℤ} (h : ∀ l i, RowBound (Z l i) H)
    (l : Λ) (y : σ → Y) (x : σ → X) :
    (wireNum Z l y x).natAbs ≤ H ^ Fintype.card σ :=
  (Finset.single_le_sum (f := fun t => (wireNum Z l y t).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (wire_rows h l y)

variable [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field K]

/-- The forward channel matrices are the literal numerators. -/
def channelNum (R : Λ → σ → Layer X Y d) (l : Λ) (i : σ) : Matrix Y X ℤ :=
  (R l i).num

/-- Inverse coefficients at the middle vertex for any coefficient field. -/
noncomputable def wireInv (K : Type*) [Field K] (R : Λ → σ → Layer X Y d)
    (l : Λ) (x : σ → X) (y : σ → Y) : K :=
  rawInv K (tensorLayer (d := fun _ => d) (R l)) x y

theorem wire_left (R : Λ → σ → Layer X Y d) (hd : (d : K) ≠ 0)
    (l : Λ) (x' x : σ → X) :
    ∑ y, wireInv K R l x' y * (wireNum (channelNum R) l y x : K) =
      if x' = x then 1 else 0 := by
  have h := raw_left (tensorLayer (d := fun _ => d) (R l))
    (tensor_den_ne (D := fun _ => d) fun _ => hd)
  have he := congrArg (fun M : Matrix (σ → X) (σ → X) K => M x' x) h
  simp only [Matrix.mul_apply, Matrix.one_apply] at he
  exact he

theorem wire_right (R : Λ → σ → Layer X Y d) (hd : (d : K) ≠ 0)
    (l : Λ) (y' y : σ → Y) :
    ∑ x, (wireNum (channelNum R) l y' x : K) * wireInv K R l x y =
      if y' = y then 1 else 0 := by
  have h := raw_right (tensorLayer (d := fun _ => d) (R l))
    (tensor_den_ne (D := fun _ => d) fun _ => hd)
  have he := congrArg (fun M : Matrix (σ → Y) (σ → Y) K => M y' y) h
  simp only [Matrix.mul_apply, Matrix.one_apply] at he
  exact he

theorem wire_left_rat (R : Λ → σ → Layer X Y d) (hd : 0 < d)
    (l : Λ) (x' x : σ → X) :
    ∑ y, wireInv ℚ R l x' y * (wireNum (channelNum R) l y x : ℚ) =
      if x' = x then 1 else 0 := wire_left R (Nat.cast_ne_zero.mpr hd.ne') l x' x

theorem wire_left_prime [Fact p.Prime] (R : Λ → σ → Layer X Y d)
    (hd : 0 < d) (hp : d < p) (l : Λ) (x' x : σ → X) :
    ∑ y, wireInv (ZMod p) R l x' y * (wireNum (channelNum R) l y x : ZMod p) =
      if x' = x then 1 else 0 :=
  wire_left R (fun he => Nat.not_dvd_of_pos_of_lt hd hp ((ZMod.natCast_eq_zero_iff _ _).mp he))
    l x' x

omit [Fintype σ] [DecidableEq σ] in
theorem rawInv_divInt (R : Layer X Y d) (x : X) (y : Y) :
    rawInv ℚ R x y = Rat.divInt (R.back x y) ((d : ℤ)^2) := by
  rw [Rat.divInt_eq_div, Int.cast_pow, Int.cast_natCast, div_eq_mul_inv, mul_comm]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem rawInv_rat (R : Layer X Y d) (hd : (d : K) ≠ 0) :
    (rawInv ℚ R).map (Rat.cast : ℚ → K) = rawInv K R := by
  have hc : (((d : ℤ)^2 : ℤ) : K) ≠ 0 := by
    rw [Int.cast_pow, Int.cast_natCast]
    exact pow_ne_zero 2 hd
  ext x y
  rw [Matrix.map_apply, rawInv_divInt, Rat.cast_divInt_of_ne_zero _ hc,
    Int.cast_pow, Int.cast_natCast, div_eq_mul_inv, mul_comm]
  rfl

theorem wireInv_rat (R : Λ → σ → Layer X Y d) (hd : (d : K) ≠ 0)
    (l : Λ) (x : σ → X) (y : σ → Y) :
    (wireInv ℚ R l x y : K) = wireInv K R l x y :=
  congrArg (fun M : Matrix (σ → X) (σ → Y) K => M x y)
    (rawInv_rat (tensorLayer (d := fun _ => d) (R l))
      (tensor_den_ne (D := fun _ => d) fun _ => hd))

theorem wire_left_cast [CharP K p] (R : Λ → σ → Layer X Y d)
    (hd : 0 < d) (hp : d < p) (l : Λ) (x' x : σ → X) :
    ∑ y, (wireInv ℚ R l x' y : K) * ((wireNum (channelNum R) l y x : ℚ) : K) =
      if x' = x then 1 else 0 := by
  have hc : (d : K) ≠ 0 :=
    fun he => Nat.not_dvd_of_pos_of_lt hd hp ((CharP.cast_eq_zero_iff K p d).mp he)
  simp only [wireInv_rat _ hc, Rat.cast_intCast]
  exact wire_left R hc l x' x

end Singmaster.Packet

