module
public import Resonant.Passage.Copies

@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


abbrev Param := Set.Icc (0:ℝ) 1

def aim (b : ℕ → ℝ) (e : ℝ) (t : Param) (n : ℕ) := b n + (t:ℝ)*e

def Around (b : ℕ → ℝ) (B g p : ℝ) :=
  ∀ n, |b n| ≤ B → n ≠ 0 ∧ g ≤ b n - b (n-1) ∧ g ≤ b (n+1) - b n ∧
    |b (n-1)| ≤ |b n| + p ∧ |b (n+1)| ≤ |b n| + p

structure Track (U : Param → ℕ → ℝ) (b : ℕ → ℝ) (e B g p K r : ℝ) : Prop where
  neighbors : Around b B g p
  width : 0 < p
  radius : 0 ≤ r
  ordered : ∀ t, Monotone (U t)
  start : ∀ n, |b n| ≤ B → ∀ σ, U 0 (ix n σ) = b n
  pair : ∀ t n, |b n| ≤ B → Two (U t) (aim b e t n) r
  speed : ∀ s t n, |b n| ≤ B → ∀ σ, |U t (ix n σ) - U s (ix n σ)| ≤ |(t:ℝ)-s| * K

variable {U : Param → ℕ → ℝ} {b₀ : ℕ → ℝ} {ρ₀ : ℝ}

def OnTarget (U : Param → ℕ → ℝ) (b : ℕ → ℝ) (e B D r : ℝ) (t : Param) :=
  ∀ n, |b n| + D*t ≤ B → ∀ σ, |U t (ix n σ) - aim b e t n| ≤ r

namespace Track
variable (H : Track U b₀ e B₀ g₀ p₀ K r)
include H

lemma init (d : ℝ) : OnTarget U b₀ e B₀ d r 0 := by
  intro n hn σ
  simp only [Set.Icc.coe_zero,mul_zero,add_zero] at hn
  simpa [aim,H.start n hn σ] using H.radius

lemma move {s t : Param} (ht : |(t:ℝ)-s| * (K+|e|) + 2*r < g₀)
    (hd : 0 < d) (hn : |b₀ n| + d*s ≤ B₀) (hs : OnTarget U b₀ e B₀ d r s)
    (σ : Bool) :
    |U t (ix n σ) - aim b₀ e t n| < g₀-r := by
  have hx := H.speed s t n (le_of_add_le_of_nonneg_left hn (mul_nonneg hd.le s.2.1)) σ
  have hy := hs n hn σ
  have hz : |aim b₀ e t n - aim b₀ e s n| = |(t:ℝ)-s| * |e| := by
    rw [← abs_mul,aim,aim]
    congr 1
    ring
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  obtain ⟨h₅,h₆⟩ := abs_le.mp hz.le
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,ht]

lemma step {s t : Param} (hd : 0 < d) (hg : d*((t:ℝ)-s) = p₀)
    (ht : |(t:ℝ)-s| * (K+|e|) + 2*r < g₀)
    (hs : OnTarget U b₀ e B₀ d r s) : OnTarget U b₀ e B₀ d r t := by
  intro n hn σ
  have hx := le_of_add_le_of_nonneg_left hn (mul_nonneg hd.le t.2.1)
  obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := H.neighbors n hx
  apply (H.pair t n hx).read (H.ordered t) hz
  · have hh := H.move ht hd (n := n-1) (by linarith only [hn,hg,h₃]) hs true
    unfold aim at *
    linarith only [(abs_lt.mp hh).2,h₁]
  have hh := H.move ht hd (n := n+1) (by linarith only [hn,hg,h₄]) hs false
  unfold aim at *
  linarith only [(abs_lt.mp hh).1,h₂]

end Track


end Corner.Passage
