module
public import Resonant.SeedSeries.Split

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

lemma Split.mixed (hy : Split O k j Y) (ho : Patch O) (hN : 1 ≤ N) :
    Split O k (j+1) (RefBuild.mixed rho Y) := by
  have hs := (hy.total ho hN).reg ho.isOpen
  obtain ⟨F,hf,hr⟩ := hy
  refine ⟨_,(hf.mix ho (ho.quad hN)).drop ho (ho.quad hN)
    (show k+1-(j+1) ≤ k+1-j-1 by omega),?_⟩
  have ht := Tier.drop (Tier.mix hr ho ho.free) ho ho.free
    (by omega : 2*k+2-(j+1) ≤ 2*k+2-j-1)
  exact ht.congr (mixed_sub ho hs (hf.reg ho.isOpen)).symm

lemma Split.slow (hy : Split O k j Y) (ho : Patch O) (hN : 1 ≤ N) :
    Split O k (j+2) (RefBuild.slow Y) := by
  have hs := (hy.total ho hN).reg ho.isOpen
  obtain ⟨F,hf,hr⟩ := hy
  refine ⟨_,(hf.lap ho (ho.quad hN)).drop ho (ho.quad hN)
    (show k+1-(j+2) ≤ k+1-j-2 by omega),?_⟩
  have ht := Tier.drop (Tier.lap hr ho ho.free) ho ho.free
    (by omega : 2*k+2-(j+2) ≤ 2*k+2-j-2)
  exact ht.congr (slow_sub hs (hf.reg ho.isOpen)).symm

lemma Split.mult (hy : Split O k j Y) (hz : Span O (Rot O) Z)
    (ho : Patch O) (hN : 1 ≤ N) : Split O k j (Y*Z) := by
  obtain ⟨F,hf,hr⟩ := hy
  refine ⟨_,hf.radial_right hz (ho.quad hN),?_⟩
  rw [← sub_mul]
  exact Tier.radial_right hr hz ho.free

lemma Split.cross (hy : Split O k i Y) (hz : Split O k j Z)
    (ho : Patch O) (hN : 1 ≤ N) (he : i+j = n) : Split O k n (Y*Z) := by
  have ht := (hy.total ho hN).prod (hz.total ho hN)
  exact Split.high (Tier.drop ht ho ho.free (by omega))

lemma Setup.products (h : Setup B D O) (hN : 2 ≤ N) (hv : Calibrated v) (j : ℕ)
    (hh : ∀ i < j+1, Split O k i (delta B D i)) :
    Split O k (j+1) (interaction B D j) := by
  have hr := SeedSeries.base hN hv h.toPatch D h.base
  have hn : 1 ≤ N := by omega
  apply Split.sum
  intro i hi
  have ht := Finset.mem_range.mp hi
  have h₁ := hh (i+1) (by omega)
  have h₂ := hh (j-i) (by omega)
  apply Split.add _ (h₁.cross h₂ h.toPatch hn (by omega))
  apply Split.add ((h₁.mult (hr _) h.toPatch hn).raise h.toPatch hn (by omega))
  rw [mul_comm]
  exact (h₂.mult (hr _) h.toPatch hn).raise h.toPatch hn (by omega)

end Corner.SeedSeries
