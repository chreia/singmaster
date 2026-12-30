module

public import Pascal.Numeric.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Quantitative cancellation on a single prime interval

Each interface is a proposition about the indicated finite sums.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric

open Finset Real

def sigma (T : ℕ) : ℝ := 1 / (T:ℝ)^10
def eta (T : ℕ) : ℝ := 1 / (T:ℝ)^3
def eps (T : ℕ) : ℝ := 1 / (T:ℝ)^50
def freq (T : ℕ) : ℕ := T^12

structure Scale (T : ℕ) (P : ℝ) : Prop where
  large : 1000000 ≤ T
  pos : 1 < P
  huge : (T:ℝ)^20 ≤ log P
  powers : (10*(T:ℝ))^(10*T) < P ^ (1/(100*(T:ℝ)^3))
  logs : ((T:ℝ)*log P)^100 < P ^ (sigma T / 10)
  small : sigma T ≤ 1/(100*(T:ℝ)^3)

theorem Scale.log_one {T : ℕ} {P : ℝ} (s : Scale T P) : 1 ≤ log P :=
  (one_le_pow₀ (show (1:ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by have := s.large; omega))).trans s.huge

def phase (Y a b : ℝ) (j l n : ℕ) : ℝ :=
  a * (Y / n)^j + b * (Y / n)^l

def IntCancel (T : ℕ) (P : ℝ) : Prop :=
  ∀ {Y a b : ℝ} {j l u v : ℕ},
    P ^ (1/(5:ℝ)) ≤ Y → Y ≤ P → Y/2 ≤ u → (v:ℝ) ≤ 4*Y →
    1 ≤ j → 1 ≤ l → 1000*j ≤ T → 1000*l ≤ T →
    P ^ (1/(T:ℝ)) ≤ |a| → |a| ≤ P ^ ((T:ℝ)/100) →
    |b| ≤ |a| * P ^ (-1/(T:ℝ)) →
    ‖∑ n ∈ Icc u v, eC (phase Y a b j l n)‖ ≤ Y * P ^ (-sigma T)

def band (P : ℝ) : Finset ℕ := Ioc ⌊P⌋₊ ⌊4*P⌋₊
def primes (P : ℝ) : Finset ℕ := (band P).filter Nat.Prime
def weight (P : ℝ) : ℝ := ∑ p ∈ primes P, log (p:ℝ)
def avg (P : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ p ∈ primes P, (log (p:ℝ) : ℂ) * f p) / (weight P : ℂ)

def PrimeCancel (T : ℕ) (P : ℝ) : Prop :=
  ∀ {a b : ℝ} {j l : ℕ},
    1 ≤ j → 1 ≤ l → 1000*j ≤ T → 1000*l ≤ T →
    P ^ (4/(T:ℝ)) ≤ |a| → |a| ≤ P ^ ((T:ℝ)/1000) →
    |b| ≤ |a| * P ^ (-4/(T:ℝ)) →
    ‖avg P (fun n => eC (phase P a b j l n))‖ ≤ eps T

def Uniform (T : ℕ) (P : ℝ) (Z : ℕ → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 → h.natAbs < freq T →
    ‖avg P (fun n => eC ((h:ℝ)*Z n))‖ ≤ eps T

def Cross (T : ℕ) (P : ℝ) (Z W : ℕ → ℝ) (h : ℤ) : Prop :=
  ‖avg P (fun n => eC ((h:ℝ)*Z n-W n))‖ ≤ eps T

def test (P : ℝ) (Z W : ℕ → ℝ) : ℂ :=
  avg P (fun n => ((Int.fract (Z n) : ℝ) : ℂ) * eC (-W n))

structure Fourier (T : ℕ) (P : ℝ) : Prop where
  main : ∀ {Z : ℕ → ℝ}, Uniform T P Z → 1/10 ≤ ‖test P Z Z‖
  off : ∀ {Z W : ℕ → ℝ}, Uniform T P Z →
    (∀ h : ℤ, h.natAbs < freq T → Cross T P Z W h) →
    ‖test P Z W‖ ≤ 1000 * eta T
  close : ∀ {Z Z' W : ℕ → ℝ}, Uniform T P Z →
    (∀ n ∈ primes P, |Z n - Z' n| ≤ eta T) →
    ‖test P Z W - test P Z' W‖ ≤ 1000 * eta T

end Singmaster.Numeric
