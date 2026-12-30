module

public import Pascal.Prices.Geometry
public import Pascal.Prices.Middle
public import Pascal.Products.Schedule

/-!
# Three routes on one grid

The common route connects the two mask boxes. The outside route
ends at the buffer. The middle route starts in the inner box and
ends at the largest box. All use the same alphabet.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Hermite Transport

def level (h a : ℕ) := 4^(h-a)
def channelOrder (h d : ℕ) := 4^h / 4^d
def outsideBlocks (j g v R h : ℕ) := h-(j+g+3+v+R)
def innerBase (h v R : ℕ) := level h (v+2*R+1)
def repairAperture (j g R : ℕ) := 2^(aperture (j+g)+R)

structure Dyadic (L j g v R d h : ℕ) : Prop where
  positive : 0 < L
  degree : 2*L ≤ aperture j
  gap : 1 ≤ R
  room : j+g+3+v+2*R ≤ h
  extra : aperture (j+g)+2*d ≤ h

variable {L j g v R d h : ℕ}

theorem level_pos (h a : ℕ) : 0 < level h a := by unfold level; positivity

theorem level_mono {a b : ℕ} (h : ℕ) (hle : a ≤ b) : level h b ≤ level h a :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hle _)

theorem level_le (h a : ℕ) : level h a ≤ 4^h :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem level_mul {a b : ℕ} (hab : a+b ≤ h) :
    level h (a+b)*4^b = level h a := by
  rw [level, level, ← pow_add]
  congr 1
  omega

theorem channel_order_le (h d : ℕ) : channelOrder h d ≤ 4^h :=
  Nat.div_le_self _ _

theorem box_add (j g : ℕ) : 4*(base j * 4^g) = boxExp (j+g) := by
  rw [← Nat.mul_assoc, ← boxExp, boxExp_eq, boxExp_eq, ← pow_add,
    show j+3+g = j+g+3 by omega]

theorem aperture_pos (j : ℕ) : 0 < aperture j := by unfold aperture; positivity

namespace Dyadic

variable (s : Dyadic L j g v R d h)
include s

theorem block_count : d ≤ h := by have := s.extra; omega

theorem order_eq : channelOrder h d = 4^(h-d) := Products.dyadic_power s.block_count

theorem order_pos : 0 < channelOrder h d := by rw [s.order_eq]; positivity

theorem order_dvd : 2^(aperture (j+g)+h) ∣ channelOrder h d := by
  rw [s.order_eq, show (4:ℕ) = 2^2 by decide, ← pow_mul]
  exact Nat.pow_dvd_pow _ (by have := s.extra; omega)

theorem repair_dvd : repairAperture j g R ∣ channelOrder h d :=
  (Nat.pow_dvd_pow 2 (show aperture (j+g)+R ≤ aperture (j+g)+h by
    have := s.room
    omega)).trans s.order_dvd

theorem repair_le : repairAperture j g R ≤ channelOrder h d :=
  Nat.le_of_dvd s.order_pos s.repair_dvd

theorem full_mul : level h v * 4^v = 4^h :=
  Nat.pow_sub_mul_pow _ (by have := s.room; omega)

theorem buffer_mul : level h (v+R) * 4^R = level h v :=
  level_mul (by have := s.room; omega)

theorem inner_mul : level h (v+2*R) * 4^R = level h (v+R) := by
  rw [show v+2*R = v+R+R by omega]
  exact level_mul (by have := s.room; omega)

theorem inner_eq : 4*innerBase h v R = level h (v+2*R) := by
  rw [mul_comm]
  exact level_mul (a := v+2*R) (b := 1) (by have := s.room; omega)

theorem inner_last : 4*(innerBase h v R * 4^(2*R)) = level h v := by
  rw [← Nat.mul_assoc, s.inner_eq]
  exact level_mul (by have := s.room; omega)

theorem outside_last : 4*(base (j+g) * 4^(outsideBlocks j g v R h)) =
    level h (v+R) := by
  rw [box_add, boxExp_eq, level]
  congr 1
  unfold outsideBlocks
  have := s.room
  omega

theorem inner_ge : boxExp (j+g) ≤ level h (v+2*R) := by
  rw [boxExp_eq, level]
  exact Nat.pow_le_pow_right (by decide) (by have := s.room; omega)

theorem base_ge : base (j+g) ≤ innerBase h v R := by
  have h := s.inner_ge
  rw [← s.inner_eq, boxExp] at h
  omega

theorem common : Layout L (channelOrder h d) (base j) g (aperture j) (level h v) := by
  have hh := s.room
  refine ⟨s.positive, s.order_pos, aperture_pos _, ?_, ?_, ?_⟩
  · unfold base
    have := s.degree
    omega
  · apply dvd_trans _ s.order_dvd
    exact Nat.pow_dvd_pow _ (by have := aperture_mono j g; omega)
  · rw [box_add]
    exact s.inner_ge.trans (level_mono _ (by omega))

theorem outside : Layout L (channelOrder h d) (base (j+g)) (outsideBlocks j g v R h)
    (aperture (j+g)) (level h v) := by
  refine ⟨s.positive, s.order_pos, aperture_pos _, ?_, ?_, ?_⟩
  · unfold base
    have := s.degree.trans (aperture_mono j g)
    omega
  · apply dvd_trans _ s.order_dvd
    exact Nat.pow_dvd_pow _ (by unfold outsideBlocks; omega)
  · rw [s.outside_last]
    exact level_mono _ (by omega)

theorem middle : Layout L (channelOrder h d) (innerBase h v R) (2*R) (aperture (j+g))
    (level h v) := by
  refine ⟨s.positive, s.order_pos, aperture_pos _, s.outside.wide.trans s.base_ge,
    ?_,s.inner_last.le⟩
  apply dvd_trans _ s.order_dvd
  exact Nat.pow_dvd_pow _ (by have := s.room; omega)

end Dyadic
end Singmaster.Prices
